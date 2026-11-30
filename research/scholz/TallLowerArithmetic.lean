import Mathlib

/-!
Arithmetic-only preparation for the Tall doubled exponent.

This file records the exact binary scale certificate for
`A = c3(m) * 2^(m+k+4) + c4(m)`.  It deliberately does not state a lower
bound for an addition-chain length: the bridge from binary support (or
`Nat.log`) to such a lower bound is not formalized here.
-/

set_option autoImplicit false

namespace ScholzTallArithmetic

def c3 (m : ℕ) : ℕ := 2 ^ (m + 4) + 2 ^ (m + 2) + 3

def c4 (m : ℕ) : ℕ := 2 ^ (m + 3) + 2 ^ (m + 2) + 2

def span (m k : ℕ) : ℕ := m + k + 4

def tallA (m k : ℕ) : ℕ := c3 m * 2 ^ (span m k) + c4 m

theorem c3_lower (m : ℕ) : 2 ^ (m + 4) ≤ c3 m := by
  dsimp [c3]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem c3_upper (m : ℕ) (hm : 0 < m) : c3 m + 1 ≤ 2 ^ (m + 5) := by
  have hm2 : 3 ≤ m + 2 := by omega
  have hy : 2 ^ 3 ≤ (2 : ℕ) ^ (m + 2) :=
    Nat.pow_le_pow_right (by decide) hm2
  have hpow : (2 : ℕ) ^ (m + 5) = 2 ^ (m + 4) * 2 := by
    rw [show m + 5 = (m + 4) + 1 by omega, pow_succ]
  have hpow4 : (2 : ℕ) ^ (m + 4) = 2 ^ (m + 2) * 4 := by
    rw [show m + 4 = (m + 2) + 2 by omega, pow_add]
    norm_num
  dsimp [c3]
  rw [hpow]
  rw [hpow4]
  omega

theorem c4_upper (m : ℕ) (hm : 0 < m) : c4 m < 2 ^ (m + 4) := by
  have hm2 : 3 ≤ m + 2 := by omega
  have hy : 2 ^ 3 ≤ (2 : ℕ) ^ (m + 2) :=
    Nat.pow_le_pow_right (by decide) hm2
  have hpow : (2 : ℕ) ^ (m + 4) = 2 ^ (m + 2) * 4 := by
    rw [show m + 4 = (m + 2) + 2 by omega, pow_add]
    norm_num
  dsimp [c4]
  rw [show (2 : ℕ) ^ (m + 3) = 2 ^ (m + 2) * 2 by
    rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]]
  rw [hpow]
  omega

theorem tallA_lower (m k : ℕ) :
    2 ^ (2 * m + k + 8) ≤ tallA m k := by
  have he : (m + k + 4) + (m + 4) = 2 * m + k + 8 := by omega
  calc
    2 ^ (2 * m + k + 8) = 2 ^ (m + k + 4) * 2 ^ (m + 4) := by
      rw [← pow_add, he]
    _ ≤ 2 ^ (m + k + 4) * c3 m := by
      exact Nat.mul_le_mul_left _ (c3_lower m)
    _ = c3 m * 2 ^ (m + k + 4) := by rw [Nat.mul_comm]
    _ ≤ tallA m k := by
      dsimp [tallA, span]
      omega

theorem tallA_upper (m k : ℕ) (hm : 0 < m) :
    tallA m k < 2 ^ (2 * m + k + 9) := by
  have hc3 := c3_upper m hm
  have hc4 := c4_upper m hm
  have hs : m + 4 ≤ m + k + 4 := by omega
  have hpow : (2 : ℕ) ^ (m + 4) ≤ 2 ^ (m + k + 4) :=
    Nat.pow_le_pow_right (by decide) hs
  have hc4s : c4 m < 2 ^ (m + k + 4) := lt_of_lt_of_le hc4 hpow
  have hsplit : c3 m * 2 ^ (m + k + 4) + c4 m <
      (c3 m + 1) * 2 ^ (m + k + 4) := by
    calc
      c3 m * 2 ^ (m + k + 4) + c4 m <
          c3 m * 2 ^ (m + k + 4) + 2 ^ (m + k + 4) :=
        Nat.add_lt_add_left hc4s _
      _ = (c3 m + 1) * 2 ^ (m + k + 4) := by ring
  have hmul : (c3 m + 1) * 2 ^ (m + k + 4) ≤
      2 ^ (m + 5) * 2 ^ (m + k + 4) :=
    Nat.mul_le_mul_right _ hc3
  have he : (m + 5) + (m + k + 4) = 2 * m + k + 9 := by omega
  calc
    tallA m k = c3 m * 2 ^ (m + k + 4) + c4 m := by rfl
    _ < (c3 m + 1) * 2 ^ (m + k + 4) := hsplit
    _ ≤ 2 ^ (m + 5) * 2 ^ (m + k + 4) := hmul
    _ = 2 ^ (2 * m + k + 9) := by rw [← pow_add, he]

theorem tallA_log (m k : ℕ) (hm : 0 < m) :
    Nat.log 2 (tallA m k) = 2 * m + k + 8 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact tallA_lower m k
  · exact tallA_upper m k hm

theorem bits_mul_pow {x s : ℕ} (hx : 0 < x) :
    (x * 2 ^ s).bits = List.replicate s false ++ x.bits := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [pow_succ]
      have he : x * (2 ^ s * 2) = 2 * (x * 2 ^ s) := by ring
      rw [he]
      have hprod : 0 < x * 2 ^ s := Nat.mul_pos hx (by positivity)
      rw [Nat.bit0_bits _ hprod.ne']
      simp [ih, List.replicate_succ]

theorem count_false_replicate (n : ℕ) :
    (List.replicate n false).count true = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

theorem bits_count_add_mul_pow {x y s : ℕ} (hx : 0 < x) (hy : y < 2 ^ s) :
    (x * 2 ^ s + y).bits.count true = y.bits.count true + x.bits.count true := by
  induction s generalizing y with
  | zero =>
      have : y = 0 := by omega
      subst y
      simp
  | succ s ih =>
      by_cases hy0 : y = 0
      · subst y
        rw [Nat.add_zero, bits_mul_pow hx]
        simp [count_false_replicate]
      · have hpow : (2 : ℕ) ^ (s + 1) = 2 ^ s * 2 := by
          simpa using (pow_succ (2 : ℕ) s)
        have hy' : y < 2 ^ s * 2 := by
          rw [← hpow]
          exact hy
        have hz : Nat.div2 y < 2 ^ s := by
          rw [Nat.div2_val]
          exact (Nat.div_lt_iff_lt_mul (by decide)).2 hy'
        have hybit : y = Nat.bit (Nat.bodd y) (Nat.div2 y) :=
          (Nat.bit_bodd_div2 y).symm
        have hdiv : Nat.div2 y = 0 → Nat.bodd y = true := by
          intro hdiv
          have hybit' : y = Nat.bit (Nat.bodd y) 0 := by simpa [hdiv] using hybit
          rw [hybit'] at hy0
          cases hb : Nat.bodd y <;> simp [hb] at hy0 ⊢
        have hq : x * 2 ^ s + Nat.div2 y = 0 → Nat.bodd y = true := by
          intro hq
          apply hdiv
          omega
        have hval : y = 2 * Nat.div2 y + (Nat.bodd y).toNat := by
          calc
            y = Nat.bit (Nat.bodd y) (Nat.div2 y) := (Nat.bit_bodd_div2 y).symm
            _ = 2 * Nat.div2 y + (Nat.bodd y).toNat := Nat.bit_val _ _
        have hsum : x * 2 ^ (s + 1) + y =
            Nat.bit (Nat.bodd y) (x * 2 ^ s + Nat.div2 y) := by
          calc
            x * 2 ^ (s + 1) + y =
                x * (2 ^ s * 2) + (2 * Nat.div2 y + (Nat.bodd y).toNat) := by
                  rw [hpow]
                  exact congrArg (fun z => x * (2 ^ s * 2) + z) hval
            _ = 2 * (x * 2 ^ s + Nat.div2 y) + (Nat.bodd y).toNat := by ring
            _ = Nat.bit (Nat.bodd y) (x * 2 ^ s + Nat.div2 y) := by
              rw [Nat.bit_val]
        have hbitsy : y.bits = Nat.bodd y :: (Nat.div2 y).bits := by
          calc
            y.bits = (Nat.bit (Nat.bodd y) (Nat.div2 y)).bits := congrArg Nat.bits hybit
            _ = Nat.bodd y :: (Nat.div2 y).bits := Nat.bits_append_bit _ _ hdiv
        rw [hsum]
        rw [Nat.bits_append_bit _ _ hq]
        rw [hbitsy]
        cases hb : Nat.bodd y <;> simp [hb, ih hz] <;> omega

def binaryWeight (n : ℕ) : ℕ := n.bits.count true

/- `binaryWeight` is the pinned kernel's direct binary-support count.  In
Tall's range it supplies the formal analogue of the asserted popcount fact;
no theorem connecting it to addition-chain length is claimed below. -/

theorem binaryWeight_one : binaryWeight 1 = 1 := by
  norm_num [binaryWeight]

theorem binaryWeight_two : binaryWeight 2 = 1 := by
  change (2 : ℕ).bits.count true = 1
  rw [show (2 : ℕ) = 2 * 1 by norm_num, Nat.bit0_bits 1 (by decide)]
  simp

theorem binaryWeight_three : binaryWeight 3 = 2 := by
  change (3 : ℕ).bits.count true = 2
  rw [show (3 : ℕ) = 2 * 1 + 1 by norm_num, Nat.bit1_bits 1]
  simp

theorem binaryWeight_pow_two (r : ℕ) : binaryWeight (2 ^ r) = 1 := by
  have hbits := bits_mul_pow (x := 1) (s := r) (by omega)
  change (2 ^ r).bits.count true = 1
  rw [show (2 : ℕ) ^ r = 1 * 2 ^ r by simp, hbits]
  simp [binaryWeight, count_false_replicate]

theorem binaryWeight_eq_count_bits (n : ℕ) : binaryWeight n = n.bits.count true := rfl

theorem binaryWeight_add_mul_pow {x y s : ℕ} (hx : 0 < x) (hy : y < 2 ^ s) :
    binaryWeight (x * 2 ^ s + y) = binaryWeight y + binaryWeight x := by
  exact bits_count_add_mul_pow hx hy

theorem c3_tail_lt (m : ℕ) (hm : 0 < m) :
    2 ^ (m + 2) + 3 < 2 ^ (m + 4) := by
  have hm2 : 3 ≤ m + 2 := by omega
  have hy : 2 ^ 3 ≤ (2 : ℕ) ^ (m + 2) :=
    Nat.pow_le_pow_right (by decide) hm2
  have hpow : (2 : ℕ) ^ (m + 4) = 2 ^ (m + 2) * 4 := by
    rw [show m + 4 = (m + 2) + 2 by omega, pow_add]
    norm_num
  rw [hpow]
  omega

theorem c4_tail_lt (m : ℕ) (hm : 0 < m) :
    2 ^ (m + 2) + 2 < 2 ^ (m + 3) := by
  have hm2 : 3 ≤ m + 2 := by omega
  have hy : 2 ^ 3 ≤ (2 : ℕ) ^ (m + 2) :=
    Nat.pow_le_pow_right (by decide) hm2
  have hpow : (2 : ℕ) ^ (m + 3) = 2 ^ (m + 2) * 2 := by
    rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]
  rw [hpow]
  omega

theorem binaryWeight_c3 (m : ℕ) (hm : 0 < m) : binaryWeight (c3 m) = 4 := by
  have htail := binaryWeight_add_mul_pow (x := 1) (y := 2 ^ (m + 2) + 3)
    (s := m + 4) (by omega) (c3_tail_lt m hm)
  have htail' := binaryWeight_add_mul_pow (x := 1) (y := 3)
    (s := m + 2) (by omega) (by
      have hm2 : 3 ≤ m + 2 := by omega
      exact Nat.lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by decide) hm2))
  calc
    binaryWeight (c3 m) = binaryWeight (2 ^ (m + 2) + 3) + binaryWeight 1 := by
      simpa [c3, Nat.add_assoc] using htail
    _ = (binaryWeight 3 + binaryWeight 1) + binaryWeight 1 := by
      rw [show binaryWeight (2 ^ (m + 2) + 3) =
          binaryWeight 3 + binaryWeight 1 by simpa using htail']
    _ = 4 := by rw [binaryWeight_three, binaryWeight_one]

theorem binaryWeight_c4 (m : ℕ) (hm : 0 < m) : binaryWeight (c4 m) = 3 := by
  have htail := binaryWeight_add_mul_pow (x := 1) (y := 2 ^ (m + 2) + 2)
    (s := m + 3) (by omega) (c4_tail_lt m hm)
  have htail' := binaryWeight_add_mul_pow (x := 1) (y := 2)
    (s := m + 2) (by omega) (by
      have hm2 : 3 ≤ m + 2 := by omega
      exact Nat.lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by decide) hm2))
  calc
    binaryWeight (c4 m) = binaryWeight (2 ^ (m + 2) + 2) + binaryWeight 1 := by
      simpa [c4, Nat.add_assoc] using htail
    _ = (binaryWeight 2 + binaryWeight 1) + binaryWeight 1 := by
      rw [show binaryWeight (2 ^ (m + 2) + 2) =
          binaryWeight 2 + binaryWeight 1 by simpa using htail']
    _ = 3 := by rw [binaryWeight_two, binaryWeight_one]

theorem binaryWeight_tallA (m k : ℕ) (hm : 0 < m) :
    binaryWeight (tallA m k) = 7 := by
  have hc3pos : 0 < c3 m := by
    exact lt_of_lt_of_le (by positivity) (c3_lower m)
  have hs : m + 4 ≤ m + k + 4 := by omega
  have hc4s : c4 m < 2 ^ (m + k + 4) :=
    lt_of_lt_of_le (c4_upper m hm) (Nat.pow_le_pow_right (by decide) hs)
  have hsplit := binaryWeight_add_mul_pow (x := c3 m) (y := c4 m)
    (s := m + k + 4) hc3pos hc4s
  calc
    binaryWeight (tallA m k) = binaryWeight (c4 m) + binaryWeight (c3 m) := by
      simpa [tallA, span] using hsplit
    _ = 7 := by rw [binaryWeight_c4 m hm, binaryWeight_c3 m hm]

end ScholzTallArithmetic

#print axioms ScholzTallArithmetic.tallA_log
#print axioms ScholzTallArithmetic.binaryWeight_tallA
