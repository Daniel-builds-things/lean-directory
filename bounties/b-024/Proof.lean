import SVM.SBPF.Execute

namespace SVM.SBPF
open SVM.SBPF.Memory

/-- Reading back a U16 from the address it was just written to yields the
    original value (the missing half-width coherence theorem). -/
theorem readU16_writeU16_same (mem : Mem) (addr val : Nat) (h : val < 2 ^ 16) :
    readU16 (writeU16 mem addr val) addr = val := by
  unfold readU16
  show (writeU16 mem addr val).read addr % 256 +
       (writeU16 mem addr val).read (addr + 1) % 256 * 0x100 = val
  rw [writeU16_read_at_0, writeU16_read_at_1]
  omega

/-- Generic round trip: reading back a width-`w` value written at the same
    address returns the value, provided it fits in `w` bytes. -/
theorem readByWidth_writeByWidth_same (mem : Mem) (addr val : Nat) (w : Width)
    (h : val < 2 ^ (w.bytes * 8)) :
    readByWidth (writeByWidth mem addr val w) addr w = val := by
  cases w <;> simp only [readByWidth, writeByWidth]
  · exact readU8_writeU8_same mem addr val h
  · exact readU16_writeU16_same mem addr val h
  · exact readU32_writeU32_same mem addr val h
  · exact readU64_writeU64_same mem addr val h

/-- A writable data region is also a readable data region. -/
theorem containsRange_of_containsWritable (rt : RegionTable) (addr len : Nat)
    (h : rt.containsWritable addr len = true) :
    rt.containsRange addr len = true := by
  unfold RegionTable.containsWritable RegionTable.containsRange at *
  rw [List.any_eq_true] at h ⊢
  rcases h with ⟨r, hr_mem, hr⟩
  refine ⟨r, hr_mem, ?_⟩
  simp only [Bool.and_eq_true] at hr ⊢
  exact ⟨hr.1.1, hr.2⟩

end SVM.SBPF

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hrange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true :=
    containsRange_of_containsWritable s.regions (effectiveAddr (s.regs.get dst) off) w.bytes writable
  have hbound : s.regs.get src % 2 ^ (w.bytes * 8) < 2 ^ (w.bytes * 8) :=
    Nat.mod_lt (s.regs.get src) (Nat.two_pow_pos (w.bytes * 8))
  simp only [step, writable, hrange, sameAddr, if_true]
  rw [RegFile.get_set_self s.regs dst' _ notFp]
  exact readByWidth_writeByWidth_same s.mem (effectiveAddr (s.regs.get dst) off) (s.regs.get src % 2 ^ (w.bytes * 8)) w hbound
