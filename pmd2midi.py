#!/usr/bin/env python3

import sys
import struct
import math
import traceback
from midiutil import MIDIFile

OPNA_RHYTHM_NOTES = [0x23, 0x41, 0x33, 0x2C, 0x2B, 0x3E]
SSG_RHYTHM_NOTES = [
    0x24, 0x28, 0x29, 0x2D, 0x30, 0x25, 0x26,
    0x2A, 0x2E, 0x39, 0x0A, 0x0B, 0x0C, 0x0D,
]

MIDI_RES = 48
PMD_TICKS_PER_BEAT = 48.0
NUM_LOOPS = 2
VOL_MODE = 0
VOL_BOOST = 6.0

def clamp(value, min_val=0, max_val=127):
    if value is None:
        return min_val
    if value < min_val:
        return min_val
    if value > max_val:
        return max_val
    return value

def read_le16(data, pos):
    return data[pos] | (data[pos+1] << 8)

def read_be32(data, pos):
    return (data[pos] << 24) | (data[pos+1] << 16) | (data[pos+2] << 8) | data[pos+3]

def opn_vol_to_db(tl):
    return -(tl * 3 / 4.0)

def ssg_vol_to_db(vol):
    if vol < 0x0F:
        return vol * -3.0
    return -999.0

def deltat_vol_to_db(vol):
    if vol == 0:
        return -999.0
    return math.log(vol / 255.0) * (6.0 / math.log(2.0)) + 6.0

def rhythm_vol_to_db(vol):
    if vol > 0x0F:
        vol = 0x0F
    if vol == 0:
        return -999.0
    return math.log(vol / 15.0) * (6.0 / math.log(2.0)) - 6.0

def db_to_midi(db):
    if db > 0.0:
        db = 0.0
    return int(pow(10.0, db / 40.0) * 0x7F + 0.5)

def tempo_to_midi(tempo_val):
    diff = 0x100 - tempo_val
    if diff <= 0:
        diff = 1
    ticks_per_sec = 3906.25 / diff
    mpqn = (PMD_TICKS_PER_BEAT / ticks_per_sec) * 1000000.0
    return int(mpqn + 0.5)

def pan_bits_to_midi_pan(pan):
    pan &= 0x03
    if pan == 0x01:
        return 0x7F
    elif pan == 0x02:
        return 0x00
    elif pan == 0x03:
        return 0x40
    else:
        return 0x3F

def pmd_vol_to_midi(trk_mode, vol, pan_boost):
    if vol is None:
        vol = 0
    if trk_mode == 0:
        db = opn_vol_to_db((~vol) & 0x7F)
    elif trk_mode == 1:
        db = ssg_vol_to_db((~vol) & 0x0F)
    elif trk_mode == 2:
        db = deltat_vol_to_db(vol)
    elif trk_mode == 10:
        db = opn_vol_to_db((~vol) & 0x1F)
    elif trk_mode == 11:
        db = opn_vol_to_db((~vol) & 0x3F)
    elif trk_mode == 3:
        db = rhythm_vol_to_db(vol)
    else:
        return vol // 2
    if pan_boost and trk_mode not in (1, 3):
        db -= 3.0
    db += VOL_BOOST
    return db_to_midi(db)

def pmd2mid(file_data, output_file):
    if len(file_data) < 2:
        raise ValueError("File too short")
    file_ver = file_data[0]
    song_data = bytearray(file_data[1:])

    track_infos = []
    pos = 0
    for _ in range(11):
        if pos + 1 >= len(song_data):
            break
        off = read_le16(song_data, pos)
        track_infos.append({'data_ofs': off, 'start_tick': 0})
        pos += 2

    if pos + 1 < len(song_data):
        rhythm_table_ptr = read_le16(song_data, pos)
        pos += 2
    else:
        rhythm_table_ptr = 0

    if pos + 1 < len(song_data):
        fm_ins_ptr = read_le16(song_data, pos)
        pos += 2
    else:
        fm_ins_ptr = 0

    rhythm_ptrs = []
    if rhythm_table_ptr and rhythm_table_ptr + 2 * 128 <= len(song_data):
        for i in range(128):
            rhythm_ptrs.append(read_le16(song_data, rhythm_table_ptr + 2*i))
    else:
        rhythm_ptrs = [0] * 128

    ext_fm3_infos = [{'data_ofs': 0, 'start_tick': 0} for _ in range(3)]

    track_events = {}
    track_meta = {}

    all_track_ids = list(range(11))

    class TrackState:
        def __init__(self):
            self.time = 0
            self.last_note = None
            self.hold = False
            self.porta = False
            self.volume = 0x6C
            self.pan = 0x40
            self.instrument = 0
            self.note_velocity = 0x7F
            self.early_off = 0
            self.early_off_percent = 0
            self.early_off_rand = 0
            self.detune = 0
            self.transpose = 0
            self.tempo = 200
            self.temp48 = 0x112C // (0x100 - 200)
            self.mst_loop_pos = 0
            self.mst_loop_cnt = 0
            self.vol_once = 0xFF
            self.flags = 0
            self.ssg_rhy_mask = 0
            self.opna_rhy_mask = 0
            self.opna_rhy_mst_vol = 0x3C
            self.opna_rhy_vol = [0x0F] * 6
            self.opna_rhy_pan = [0x00] * 6
            self.did_init = 0
            self.stopped = False
            self.rhy_stack_pos = 0
            self.rhy_sub_return = False
            self.ignore_early_off = False

    def add_event(events, time, etype, *args):
        events.append((time, etype, args))

    def process_track(trk_id):
        if trk_id < 6:
            trk_mode = 0
            chn = trk_id
            note_move = 12
            default_vol = 0x6C
            name = f"FM {trk_id+1}"
        elif trk_id < 9:
            trk_mode = 1
            chn = 10 + (trk_id - 6)
            note_move = 24
            default_vol = 0x08
            name = f"SSG {trk_id-5}"
        elif trk_id == 9:
            trk_mode = 2
            chn = 8
            note_move = 0
            default_vol = 0x6C
            name = "ADPCM"
        elif trk_id == 10:
            trk_mode = 3
            chn = 9
            note_move = 0
            default_vol = 0x08
            name = "Rhythm"
        elif trk_id >= 12 and trk_id < 15:
            trk_mode = 0
            chn = 6 + (trk_id - 12)
            note_move = 12
            default_vol = 0x6C
            name = f"FM3 EX {trk_id-11}"
        else:
            return

        if trk_id < 11:
            data_ofs = track_infos[trk_id]['data_ofs']
        else:
            data_ofs = ext_fm3_infos[trk_id - 12]['data_ofs']

        if data_ofs == 0 or (data_ofs < len(song_data) and song_data[data_ofs] == 0x80):
            track_meta[trk_id] = {'name': name, 'channel': chn, 'empty': True}
            return

        state = TrackState()
        state.volume = default_vol
        state.stopped = False

        in_pos = data_ofs
        last_note = None
        cur_note = None
        cur_note_vel = 0x7F

        events = []

        add_event(events, 0, 'program', chn, 0)

        if VOL_MODE == 0:
            add_event(events, 0, 'controller', chn, 7, 0x7F)
        add_event(events, 0, 'controller', chn, 10, 0x40)

        micros = tempo_to_midi(state.tempo)
        bpm = int(round(60000000.0 / micros)) if micros > 0 else 120
        add_event(events, 0, 'tempo', bpm)

        while not state.stopped:
            if in_pos >= len(song_data):
                break
            cur_cmd = song_data[in_pos]
            in_pos += 1

            if trk_mode == 3:
                if state.rhy_stack_pos == 0:
                    if cur_cmd < 0x80:
                        add_event(events, state.time, 'controller', chn, 0x3F, clamp(cur_cmd))
                        state.rhy_stack_pos = in_pos
                        in_pos = rhythm_ptrs[cur_cmd] if cur_cmd < len(rhythm_ptrs) else 0
                        continue
                else:
                    if cur_cmd == 0xFF:
                        in_pos = state.rhy_stack_pos
                        state.rhy_stack_pos = 0
                        continue
                    elif cur_cmd < 0xC0:
                        cur_note = cur_cmd
                        cur_cmd = 0x00

            if trk_mode == 3 and cur_cmd < 0x80:
                cur_cmd = cur_note

                for n in range(14):
                    if state.ssg_rhy_mask & (1 << n):
                        add_event(events, state.time, 'note_off', chn, SSG_RHYTHM_NOTES[n], 0)

                if cur_cmd < 0x80:
                    state.ssg_rhy_mask = 0
                else:
                    if in_pos < len(song_data):
                        low_byte = song_data[in_pos]
                        in_pos += 1
                        state.ssg_rhy_mask = ((cur_cmd & 0x3F) << 8) | low_byte
                    else:
                        state.ssg_rhy_mask = (cur_cmd & 0x3F) << 8

                for n in range(14):
                    if state.ssg_rhy_mask & (1 << n):
                        add_event(events, state.time, 'note_on', chn, SSG_RHYTHM_NOTES[n], clamp(cur_note_vel))

                if in_pos < len(song_data):
                    dur = song_data[in_pos]
                    in_pos += 1
                    state.time += dur
                continue

            if cur_cmd < 0x80:
                note = cur_cmd & 0x0F
                if note < 0x0C:
                    note += (cur_cmd >> 4) * 12
                    note += state.transpose + note_move
                    note = clamp(note, 0, 127)
                else:
                    note = 0xFF

                if last_note != note or not (state.flags & 0x01):
                    if state.flags & 0x01:
                        add_event(events, state.time, 'controller', chn, 0x41, 0x40)

                    if last_note != 0xFF:
                        add_event(events, state.time, 'note_off', chn, clamp(last_note, 0, 127), 0)
                    if note != 0xFF:
                        add_event(events, state.time, 'note_on', chn, clamp(note, 0, 127), clamp(cur_note_vel))
                    last_note = note

                    if (state.flags & 0x01) and not (state.flags & 0x02):
                        add_event(events, state.time, 'controller', chn, 0x41, 0x00)

                state.flags &= ~0x01

                if in_pos < len(song_data):
                    dur = song_data[in_pos]
                    in_pos += 1
                    early_cut = 0
                    if state.early_off and not state.ignore_early_off:
                        early_cut = state.early_off
                        if state.early_off_percent:
                            early_cut += (dur * state.early_off_percent) // 0x100
                        if state.early_off_rand:
                            early_cut += state.early_off_rand // 2
                        early_cut = min(early_cut, dur - 1)
                    if early_cut:
                        state.time += (dur - early_cut)
                        if last_note != 0xFF:
                            add_event(events, state.time, 'note_off', chn, clamp(last_note, 0, 127), 0)
                            last_note = 0xFF
                        state.time += early_cut
                    else:
                        state.time += dur

                if state.flags & 0x02:
                    state.flags &= ~0x02
                    add_event(events, state.time, 'controller', chn, 0x41, 0x00)

                if state.flags & 0x10:
                    state.flags &= ~0x10
                    vol_midi = pmd_vol_to_midi(trk_mode, state.vol_once, 0 if trk_mode in (1,3) else 1)
                    vol_midi = clamp(vol_midi)
                    if VOL_MODE == 0:
                        add_event(events, state.time, 'controller', chn, 7, vol_midi)
                    else:
                        cur_note_vel = vol_midi

                state.ignore_early_off = False
                continue

            if cur_cmd == 0x80:
                if state.mst_loop_pos:
                    state.mst_loop_cnt += 1
                    add_event(events, state.time, 'controller', chn, 0x6F, clamp(state.mst_loop_cnt))
                    if state.mst_loop_cnt < NUM_LOOPS:
                        in_pos = state.mst_loop_pos
                        break
                state.stopped = True
            elif cur_cmd == 0xFF:
                if in_pos < len(song_data):
                    in_pos += 1
            elif cur_cmd == 0xFE:
                if in_pos < len(song_data):
                    state.early_off = song_data[in_pos]
                    in_pos += 1
            elif cur_cmd == 0xFD:
                if in_pos < len(song_data):
                    state.volume = song_data[in_pos]
                    in_pos += 1
                    vol_midi = pmd_vol_to_midi(trk_mode, state.volume, 0 if trk_mode in (1,3) else 1)
                    vol_midi = clamp(vol_midi)
                    if VOL_MODE == 0:
                        add_event(events, state.time, 'controller', chn, 7, vol_midi)
                    else:
                        cur_note_vel = vol_midi
            elif cur_cmd == 0xFC:
                if in_pos < len(song_data):
                    temp = song_data[in_pos]
                    in_pos += 1
                    if temp < 0xFD:
                        state.tempo = temp
                        state.temp48 = 0x112C // (0x100 - state.tempo)
                        micros = tempo_to_midi(state.tempo)
                        bpm = int(round(60000000.0 / micros)) if micros > 0 else 120
                        add_event(events, state.time, 'tempo', bpm)
                    else:
                        if in_pos < len(song_data):
                            in_pos += 1
            elif cur_cmd == 0xFB:
                state.flags |= 0x01
            elif cur_cmd == 0xFA:
                if in_pos + 1 < len(song_data):
                    det = read_le16(song_data, in_pos)
                    in_pos += 2
                    state.detune = det
                    if trk_mode == 1:
                        bend = 0x2000 + (det << 5)
                    else:
                        bend = 0x2000 + (det << 7)
                    add_event(events, state.time, 'pitchbend', chn, (bend >> 0) & 0x7F, (bend >> 7) & 0x7F)
            elif cur_cmd == 0xF9:
                if in_pos + 1 < len(song_data):
                    loop_pos = read_le16(song_data, in_pos)
                    in_pos += 2
                    if loop_pos + 1 < len(song_data):
                        song_data[loop_pos + 1] = 0
            elif cur_cmd == 0xF8:
                loop_pos = in_pos
                if in_pos + 3 < len(song_data):
                    cnt = song_data[loop_pos + 1] + 1
                    song_data[loop_pos + 1] = cnt
                    if song_data[loop_pos] == 0:
                        if cnt < NUM_LOOPS:
                            in_pos = read_le16(song_data, loop_pos + 2) + 2
                        else:
                            in_pos += 4
                    else:
                        if cnt < song_data[loop_pos]:
                            in_pos = read_le16(song_data, loop_pos + 2) + 2
                        else:
                            in_pos += 4
                else:
                    in_pos += 4
            elif cur_cmd == 0xF7:
                if in_pos + 1 < len(song_data):
                    exit_pos = read_le16(song_data, in_pos)
                    if exit_pos + 1 < len(song_data):
                        if song_data[exit_pos + 1] == song_data[exit_pos] - 1:
                            in_pos = exit_pos + 4
                        else:
                            in_pos += 2
                    else:
                        in_pos += 2
                else:
                    in_pos += 2
            elif cur_cmd == 0xF6:
                state.mst_loop_pos = in_pos
                add_event(events, state.time, 'controller', chn, 0x6F, clamp(state.mst_loop_cnt))
            elif cur_cmd == 0xF5:
                if in_pos < len(song_data):
                    state.transpose = song_data[in_pos]
                    in_pos += 1
            elif cur_cmd == 0xF4:
                if trk_mode == 0:
                    state.volume = min(0x7F, state.volume + 0x04)
                elif trk_mode in (1, 3):
                    state.volume = min(0x0F, state.volume + 0x01)
                elif trk_mode == 2:
                    state.volume = min(0xFF, state.volume + 0x10)
                vol_midi = pmd_vol_to_midi(trk_mode, state.volume, 0 if trk_mode in (1,3) else 1)
                vol_midi = clamp(vol_midi)
                if VOL_MODE == 0:
                    add_event(events, state.time, 'controller', chn, 7, vol_midi)
                else:
                    cur_note_vel = vol_midi
            elif cur_cmd == 0xF3:
                if trk_mode == 0:
                    dec = 0x04
                elif trk_mode in (1, 3):
                    dec = 0x01
                elif trk_mode == 2:
                    dec = 0x10
                else:
                    dec = 0
                state.volume = max(0, state.volume - dec)
                vol_midi = pmd_vol_to_midi(trk_mode, state.volume, 0 if trk_mode in (1,3) else 1)
                vol_midi = clamp(vol_midi)
                if VOL_MODE == 0:
                    add_event(events, state.time, 'controller', chn, 7, vol_midi)
                else:
                    cur_note_vel = vol_midi
            elif cur_cmd == 0xF2:
                if in_pos + 3 < len(song_data):
                    add_event(events, state.time, 'controller', chn, 0x10, clamp(song_data[in_pos]))
                    add_event(events, state.time, 'controller', chn, 0x11, clamp(song_data[in_pos+1]))
                    add_event(events, state.time, 'controller', chn, 0x12, clamp(song_data[in_pos+2] & 0x7F))
                    add_event(events, state.time, 'controller', chn, 0x13, clamp(song_data[in_pos+3] & 0x7F))
                    depth = song_data[in_pos+2]
                    if depth < 0x10:
                        depth <<= 3
                    else:
                        depth = 0x7F
                    add_event(events, state.time, 'controller', chn, 0x01, clamp(depth))
                    in_pos += 4
            elif cur_cmd == 0xF1:
                if in_pos < len(song_data):
                    add_event(events, state.time, 'controller', chn, 0x21, clamp(song_data[in_pos]))
                    in_pos += 1
            elif cur_cmd == 0xF0:
                if in_pos + 3 < len(song_data):
                    in_pos += 4
            elif cur_cmd == 0xEF:
                if in_pos + 1 < len(song_data):
                    in_pos += 2
            elif cur_cmd == 0xEE:
                if in_pos < len(song_data):
                    noise = song_data[in_pos] + note_move
                    add_event(events, state.time, 'controller', chn, 0x54, clamp(noise))
                    in_pos += 1
            elif cur_cmd == 0xED:
                if in_pos < len(song_data):
                    add_event(events, state.time, 'controller', chn, 0x03, clamp(song_data[in_pos]))
                    in_pos += 1
            elif cur_cmd == 0xEC:
                if in_pos < len(song_data):
                    pan = song_data[in_pos]
                    in_pos += 1
                    midi_pan = pan_bits_to_midi_pan(pan)
                    state.pan = midi_pan
                    add_event(events, state.time, 'controller', chn, 10, midi_pan)
                    vol_midi = pmd_vol_to_midi(trk_mode, state.volume, 0 if trk_mode in (1,3) else 1)
                    vol_midi = clamp(vol_midi)
                    if VOL_MODE == 0:
                        add_event(events, state.time, 'controller', chn, 7, vol_midi)
                    else:
                        cur_note_vel = vol_midi
            elif cur_cmd == 0xEB:
                if in_pos < len(song_data):
                    mask = song_data[in_pos]
                    in_pos += 1
                    if mask & 0x80:
                        for n in range(6):
                            if state.opna_rhy_mask & (1 << n):
                                state.opna_rhy_mask &= ~(1 << n)
                                add_event(events, state.time, 'note_off', 9, OPNA_RHYTHM_NOTES[n], 0)
                    else:
                        for n in range(6):
                            if mask & (1 << n):
                                if state.opna_rhy_mask & (1 << n):
                                    add_event(events, state.time, 'note_off', 9, OPNA_RHYTHM_NOTES[n], 0)
                                else:
                                    state.opna_rhy_mask |= (1 << n)
                                vol = pmd_vol_to_midi(10, state.opna_rhy_vol[n], 0)
                                add_event(events, state.time, 'note_on', 9, OPNA_RHYTHM_NOTES[n], clamp(vol))
            elif cur_cmd == 0xEA:
                if in_pos < len(song_data):
                    byte = song_data[in_pos]
                    in_pos += 1
                    n = ((byte >> 5) - 1) & 0x07
                    if n < 6:
                        state.opna_rhy_vol[n] = byte & 0x1F
            elif cur_cmd == 0xE9:
                if in_pos < len(song_data):
                    byte = song_data[in_pos]
                    in_pos += 1
                    n = ((byte >> 5) - 1) & 0x07
                    if n < 6:
                        pan = pan_bits_to_midi_pan(byte & 0x03)
                        state.opna_rhy_pan[n] = pan
                        add_event(events, state.time, 'controller', 9, 0x63, 0x1C)
                        add_event(events, state.time, 'controller', 9, 0x62, OPNA_RHYTHM_NOTES[n])
                        add_event(events, state.time, 'controller', 9, 0x06, pan)
            elif cur_cmd == 0xE8:
                if in_pos < len(song_data):
                    state.opna_rhy_mst_vol = song_data[in_pos]
                    in_pos += 1
                    vol = pmd_vol_to_midi(11, state.opna_rhy_mst_vol, 0)
                    add_event(events, state.time, 'controller', 9, 7, clamp(vol))
            elif cur_cmd == 0xE7:
                if in_pos < len(song_data):
                    state.transpose += song_data[in_pos]
                    in_pos += 1
            elif cur_cmd == 0xE6:
                if in_pos < len(song_data):
                    val = song_data[in_pos]
                    in_pos += 1
                    state.opna_rhy_mst_vol += val
                    if state.opna_rhy_mst_vol & 0x80:
                        state.opna_rhy_mst_vol = 0
                    elif state.opna_rhy_mst_vol > 0x3F:
                        state.opna_rhy_mst_vol = 0x3F
                    vol = pmd_vol_to_midi(11, state.opna_rhy_mst_vol, 0)
                    add_event(events, state.time, 'controller', 9, 7, clamp(vol))
            elif cur_cmd == 0xE5:
                if in_pos + 1 < len(song_data):
                    byte = song_data[in_pos]
                    in_pos += 1
                    n = ((byte >> 5) - 1) & 0x07
                    if n < 6:
                        add_val = song_data[in_pos]
                        in_pos += 1
                        state.opna_rhy_vol[n] += add_val
                        if state.opna_rhy_vol[n] & 0x80:
                            state.opna_rhy_vol[n] = 0
                        elif state.opna_rhy_vol[n] > 0x1F:
                            state.opna_rhy_vol[n] = 0x1F
            elif cur_cmd == 0xE4:
                if in_pos < len(song_data):
                    in_pos += 1
            elif cur_cmd == 0xE3:
                if in_pos < len(song_data):
                    amount = song_data[in_pos]
                    in_pos += 1
                    if trk_mode == 0:
                        state.volume = min(0x7F, state.volume + amount)
                    elif trk_mode in (1, 3):
                        state.volume = min(0x0F, state.volume + amount)
                    else:
                        state.volume = min(0xFF, state.volume + amount)
                    vol_midi = pmd_vol_to_midi(trk_mode, state.volume, 0 if trk_mode in (1,3) else 1)
                    vol_midi = clamp(vol_midi)
                    if VOL_MODE == 0:
                        add_event(events, state.time, 'controller', chn, 7, vol_midi)
                    else:
                        cur_note_vel = vol_midi
            elif cur_cmd == 0xE2:
                if in_pos < len(song_data):
                    amount = song_data[in_pos]
                    in_pos += 1
                    state.volume = max(0, state.volume - amount)
                    vol_midi = pmd_vol_to_midi(trk_mode, state.volume, 0 if trk_mode in (1,3) else 1)
                    vol_midi = clamp(vol_midi)
                    if VOL_MODE == 0:
                        add_event(events, state.time, 'controller', chn, 7, vol_midi)
                    else:
                        cur_note_vel = vol_midi
            elif cur_cmd == 0xE1 or cur_cmd == 0xE0 or cur_cmd == 0xDF:
                if in_pos < len(song_data):
                    in_pos += 1
            elif cur_cmd == 0xDE:
                if in_pos < len(song_data):
                    amount = song_data[in_pos]
                    in_pos += 1
                    state.flags |= 0x10
                    state.vol_once = state.volume + amount
                    vol_midi = pmd_vol_to_midi(trk_mode, state.vol_once, 0 if trk_mode in (1,3) else 1)
                    vol_midi = clamp(vol_midi)
                    if VOL_MODE == 0:
                        add_event(events, state.time, 'controller', chn, 7, vol_midi)
                    else:
                        cur_note_vel = vol_midi
            elif cur_cmd == 0xDD:
                if in_pos < len(song_data):
                    amount = song_data[in_pos]
                    in_pos += 1
                    state.flags |= 0x10
                    state.vol_once = max(0, state.volume - amount)
                    vol_midi = pmd_vol_to_midi(trk_mode, state.vol_once, 0 if trk_mode in (1,3) else 1)
                    vol_midi = clamp(vol_midi)
                    if VOL_MODE == 0:
                        add_event(events, state.time, 'controller', chn, 7, vol_midi)
                    else:
                        cur_note_vel = vol_midi
            elif cur_cmd == 0xDC or cur_cmd == 0xDB:
                if in_pos < len(song_data):
                    in_pos += 1
            elif cur_cmd == 0xDA:
                if in_pos + 1 < len(song_data):
                    note_byte = song_data[in_pos]
                    in_pos += 1
                    target_note = (note_byte & 0x0F) + ((note_byte >> 4) * 12) + state.transpose + note_move
                    target_note = clamp(target_note, 0, 127)
                    if not (state.did_init & 0x02):
                        state.did_init |= 0x02
                        add_event(events, state.time, 'controller', chn, 0x05, 64)
                    add_event(events, state.time, 'controller', chn, 0x54, target_note & 0x7F)
                    add_event(events, state.time, 'controller', chn, 0x41, 0x7F)
                    state.flags |= 0x02
            elif cur_cmd == 0xD6:
                if in_pos + 1 < len(song_data):
                    in_pos += 2
            elif cur_cmd == 0xD5:
                if in_pos + 1 < len(song_data):
                    det = read_le16(song_data, in_pos)
                    in_pos += 2
                    state.detune += det
                    if trk_mode == 1:
                        bend = 0x2000 + (state.detune << 5)
                    else:
                        bend = 0x2000 + (state.detune << 7)
                    add_event(events, state.time, 'pitchbend', chn, (bend >> 0) & 0x7F, (bend >> 7) & 0x7F)
            elif cur_cmd in (0xD4, 0xD3):
                pass
            elif cur_cmd == 0xD2 or cur_cmd == 0xD0 or cur_cmd == 0xCF or cur_cmd == 0xCE:
                if in_pos < len(song_data):
                    in_pos += 1
            elif cur_cmd == 0xCD:
                if in_pos + 4 < len(song_data):
                    in_pos += 5
            elif cur_cmd in (0xCC, 0xCB, 0xCA, 0xC9, 0xC8, 0xC7):
                if in_pos < len(song_data):
                    in_pos += 1
            elif cur_cmd == 0xC6:
                for i in range(3):
                    if in_pos + 1 < len(song_data):
                        off = read_le16(song_data, in_pos)
                        in_pos += 2
                        ext_fm3_infos[i]['data_ofs'] = off
                        ext_fm3_infos[i]['start_tick'] = 0
                        all_track_ids.append(12 + i)
            elif cur_cmd == 0xC4:
                if in_pos < len(song_data):
                    state.early_off_percent = song_data[in_pos]
                    in_pos += 1
            elif cur_cmd == 0xC1:
                state.ignore_early_off = True
            elif cur_cmd == 0xC0:
                if in_pos < len(song_data):
                    mask = song_data[in_pos]
                    in_pos += 1
                    if mask >= 2:
                        if in_pos < len(song_data):
                            in_pos += 1
            elif cur_cmd in (0xBE, 0xBD, 0xBC, 0xBB, 0xBA, 0xB9, 0xB7, 0xB3, 0xB2, 0xB1):
                if in_pos < len(song_data):
                    in_pos += 1
            elif cur_cmd in (0xB8, 0xB5):
                if in_pos + 1 < len(song_data):
                    in_pos += 2
            elif cur_cmd == 0xB6:
                pass
            elif cur_cmd == 0xB4:
                if in_pos + 15 < len(song_data):
                    in_pos += 16
            else:
                print(f"Warning: unknown command {cur_cmd:02X} at track {trk_id}, pos {in_pos-1}")
                if in_pos < len(song_data):
                    in_pos += 1
                state.stopped = True

        if last_note != 0xFF:
            add_event(events, state.time, 'note_off', chn, clamp(last_note, 0, 127), 0)
        if state.ssg_rhy_mask:
            for n in range(14):
                if state.ssg_rhy_mask & (1 << n):
                    add_event(events, state.time, 'note_off', chn, SSG_RHYTHM_NOTES[n], 0)
        if state.opna_rhy_mask:
            for n in range(6):
                if state.opna_rhy_mask & (1 << n):
                    add_event(events, state.time, 'note_off', 9, OPNA_RHYTHM_NOTES[n], 0)

        track_events[trk_id] = events
        track_meta[trk_id] = {'name': name, 'channel': chn, 'empty': False}

    idx = 0
    while idx < len(all_track_ids):
        trk_id = all_track_ids[idx]
        idx += 1
        if trk_id in track_events:
            continue
        process_track(trk_id)

    track_ids = [tid for tid in track_events if track_events[tid] and not track_meta.get(tid, {}).get('empty', False)]
    if not track_ids:
        raise ValueError("No tracks with data found")

    midi = MIDIFile(len(track_ids))

    for track_idx, tid in enumerate(track_ids):
        events = track_events[tid]
        meta = track_meta[tid]
        chn = meta['channel']
        name = meta['name']

        midi.addTrackName(track_idx, 0, name)

        pending_notes = {}
        last_beat = 0.0

        for time, etype, args in events:
            time_beats = time / PMD_TICKS_PER_BEAT
            last_beat = max(last_beat, time_beats)

            if etype == 'note_on':
                ch, pitch, vel = args
                pitch = clamp(pitch, 0, 127)
                vel = clamp(vel, 0, 127)
                pending_notes[(ch, pitch)] = (time_beats, vel)
            elif etype == 'note_off':
                ch, pitch, vel = args
                pitch = clamp(pitch, 0, 127)
                key = (ch, pitch)
                if key in pending_notes:
                    start_beat, vel_start = pending_notes.pop(key)
                    if start_beat is None:
                        start_beat = 0.0
                    dur_beats = time_beats - start_beat
                    if dur_beats < 0:
                        dur_beats = 0
                    midi.addNote(track_idx, ch, pitch, start_beat, dur_beats, vel_start)
            elif etype == 'program':
                ch, prog = args
                midi.addProgramChange(track_idx, ch, time_beats, prog)
            elif etype == 'controller':
                ch, cc, val = args
                cc = clamp(cc, 0, 127)
                val = clamp(val, 0, 127)
                midi.addControllerEvent(track_idx, ch, time_beats, cc, val)
            elif etype == 'pitchbend':
                ch, lsb, msb = args
                bend = (msb << 7) | lsb
                midi.addPitchWheelEvent(track_idx, ch, time_beats, bend - 0x2000)
            elif etype == 'tempo':
                bpm = args[0]
                midi.addTempo(track_idx, time_beats, bpm)

        for (ch, pitch), (start_beat, vel) in pending_notes.items():
            if start_beat is None:
                start_beat = 0.0
            dur_beats = last_beat - start_beat
            if dur_beats < 0:
                dur_beats = 0
            midi.addNote(track_idx, ch, pitch, start_beat, dur_beats, vel)

    with open(output_file, 'wb') as f:
        midi.writeFile(f)

def main():
    if len(sys.argv) < 3:
        print("Usage: python pmd2midi.py input.m output.mid")
        sys.exit(1)
    input_file = sys.argv[1]
    output_file = sys.argv[2]
    with open(input_file, 'rb') as f:
        data = f.read()
    try:
        pmd2mid(data, output_file)
        print(f"Converted {input_file} to {output_file}")
    except Exception as e:
        print("Error:")
        traceback.print_exc()
        sys.exit(1)

if __name__ == '__main__':
    main()
