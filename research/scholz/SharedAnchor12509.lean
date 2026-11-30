import FormalConjecturesForMathlib.NumberTheory.AdditionChain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union

set_option autoImplicit false

namespace ScholzStar

def M (a : ℕ) : ℕ := 2 ^ a - 1

private theorem mersenne_pos {a : ℕ} (ha : 0 < a) : 0 < M a := by
  dsimp [M]
  have h : 2 ^ 1 ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by decide) ha
  simp only [pow_one] at h
  omega

private theorem mersenne_add (a b : ℕ) :
    M a * 2 ^ b + M b = M (a + b) := by
  dsimp [M]
  have h : 1 ≤ (2 : ℕ) ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ (2 : ℕ) ^ b := Nat.one_le_two_pow
  have hm : (2 : ℕ) ^ b ≤ 2 ^ a * 2 ^ b := Nat.le_mul_of_pos_left _ h
  rw [pow_add, Nat.sub_mul, one_mul]
  omega

private theorem mersenne_le {a n : ℕ} (han : a ≤ n) : M a ≤ M n := by
  dsimp [M]
  have hpow : (2 : ℕ) ^ a ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) han
  omega

private theorem shift_le {a k n : ℕ} (hank : a + k ≤ n) : M a * 2 ^ k ≤ M n := by
  dsimp [M]
  have hpow : (2 : ℕ) ^ (a + k) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hank
  have hmul : (2 : ℕ) ^ (a + k) = 2 ^ a * 2 ^ k := by rw [pow_add]
  have hsub : (2 ^ a - 1) * 2 ^ k = 2 ^ (a + k) - 2 ^ k := by
    rw [Nat.sub_mul, one_mul, hmul]
  rw [hsub]
  have hk1 : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_two_pow
  omega

private theorem shift_step_zero (a : ℕ) :
    M a * 2 ^ (0 + 1) = M a + M a := by
  simp [pow_succ, Nat.mul_two]

private theorem shift_step_succ (a j : ℕ) :
    M a * 2 ^ (j + 1 + 1) = M a * 2 ^ (j + 1) + M a * 2 ^ (j + 1) := by
  rw [show j + 1 + 1 = (j + 1).succ by omega, pow_succ]
  rw [← Nat.mul_assoc, Nat.mul_two]

private theorem additionChainLength_le_card_sub_one {S : Finset ℕ} {n : ℕ}
    (hpos : ∀ x ∈ S, 0 < x) (hone : 1 ∈ S) (hn : n ∈ S)
    (htop : ∀ x ∈ S, x ≤ n)
    (hstep : ∀ x ∈ S, x ≠ 1 → ∃ a ∈ S, ∃ b ∈ S, x = a + b) :
    additionChainLength n ≤ S.card - 1 := by
  let c := S.sort
  have memc {x : ℕ} : x ∈ c ↔ x ∈ S := Finset.mem_sort _
  have hone' : 1 ∈ c := memc.mpr hone
  have hne : c ≠ [] := List.ne_nil_of_mem hone'
  have hp : c.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have hle : c.Pairwise (· ≤ ·) := hp.imp le_of_lt
  have hhead : c.head? = some 1 := by
    rw [List.head?_eq_some_head hne]
    congr 1
    exact le_antisymm (hle.rel_head hone') (hpos _ (memc.mp (List.head_mem hne)))
  have hlast : c.getLast? = some n := by
    rw [List.getLast?_eq_some_getLast hne]
    congr 1
    exact le_antisymm (htop _ (memc.mp (List.getLast_mem hne))) (hle.rel_getLast (memc.mpr hn))
  refine additionChainLength_le c ⟨hhead, hp, ?_⟩ hlast ?_
  · intro x hx hx1
    obtain ⟨a, ha, b, hb, e⟩ := hstep x (memc.mp hx) hx1
    exact ⟨a, memc.mpr ha, b, memc.mpr hb, e⟩
  · change S.sort.length = S.card - 1 + 1
    rw [Finset.length_sort]
    have := Finset.card_pos.mpr ⟨1, hone⟩
    omega

def shiftSet (A : Finset ℕ) (B : ℕ → ℕ) : Finset ℕ :=
  A.biUnion (fun a => (Finset.range (B a)).image (fun j => M a * 2 ^ (j + 1)))

/--
The shared-anchor Brauer lift.  `E` contains the exponent values, while `A` contains
the anchors used for decompositions `x = a + b`.  For each anchor only the largest
needed shift is paid for, so repeated anchors share their doubling prefix.
-/
theorem shared_anchor_bound
    (n : ℕ) (E A : Finset ℕ) (B : ℕ → ℕ)
    (hEpos : ∀ x ∈ E, 0 < x) (hone : 1 ∈ E) (hn : n ∈ E)
    (hEtop : ∀ x ∈ E, x ≤ n)
    (hAsub : ∀ a ∈ A, a ∈ E)
    (hAtop : ∀ a ∈ A, ∀ j < B a, a + (j + 1) ≤ n)
    (hdecomp : ∀ x ∈ E, x ≠ 1 → ∃ a b : ℕ,
      a ∈ A ∧ a ∈ E ∧ b ∈ E ∧ b ≤ B a ∧ x = a + b)
    (hcost : ∑ a ∈ A, B a ≤ n - 1) :
    additionChainLength (M n) ≤ n - 1 + (E.card - 1) := by
  classical
  let T := E.image M
  let U := shiftSet A B
  let S := T ∪ U
  have hMmem (x : ℕ) (hx : x ∈ E) : M x ∈ T :=
    Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hposM (x : ℕ) (hx : x ∈ E) : 0 < M x := mersenne_pos (hEpos x hx)
  have hposU : ∀ u ∈ U, 0 < u := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨a, haA, hu'⟩
    rcases Finset.mem_image.mp hu' with ⟨j, hj, rfl⟩
    exact Nat.mul_pos (hposM a (hAsub a haA)) (Nat.two_pow_pos _)
  have hSpos : ∀ u ∈ S, 0 < u := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact hposM x hx
    · exact hposU u hu
  have hMtop (x : ℕ) (hx : x ∈ E) : M x ≤ M n :=
    mersenne_le (hEtop x hx)
  have hUtop : ∀ u ∈ U, u ≤ M n := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨a, haA, hu'⟩
    rcases Finset.mem_image.mp hu' with ⟨j, hj, rfl⟩
    exact shift_le (hAtop a haA j (Finset.mem_range.mp hj))
  have hStop : ∀ u ∈ S, u ≤ M n := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact hMtop x hx
    · exact hUtop u hu
  have hstepS : ∀ u ∈ S, u ≠ 1 → ∃ a ∈ S, ∃ b ∈ S, u = a + b := by
    intro u hu hu1
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      have hx1 : x ≠ 1 := by
        intro hxone
        subst x
        exact hu1 (by simp [M])
      obtain ⟨a, b, haA, haE, hbE, hbB, hxab⟩ := hdecomp x hx hx1
      have hbpos : 0 < b := hEpos b hbE
      have hshift : M a * 2 ^ b ∈ U := by
        apply Finset.mem_biUnion.mpr
        refine ⟨a, haA, ?_⟩
        apply Finset.mem_image.mpr
        refine ⟨b - 1, ?_, ?_⟩
        · simp only [Finset.mem_range]
          omega
        · congr 1
          rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hbpos))]
      exact ⟨M a * 2 ^ b, Finset.mem_union_right _ hshift,
        M b, Finset.mem_union_left _ (hMmem b hbE), by
          simpa [hxab] using (mersenne_add a b).symm⟩
    · rcases Finset.mem_biUnion.mp hu with ⟨a, haA, hu'⟩
      rcases Finset.mem_image.mp hu' with ⟨j, hj, rfl⟩
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · refine ⟨M a, Finset.mem_union_left _ (hMmem a (by
            exact hAsub a haA)),
          M a, Finset.mem_union_left _ (hMmem a (hAsub a haA)), ?_⟩
        exact shift_step_zero a
      · have hprev : M a * 2 ^ j ∈ U := by
          apply Finset.mem_biUnion.mpr
          refine ⟨a, haA, ?_⟩
          apply Finset.mem_image.mpr
          refine ⟨j - 1, ?_, ?_⟩
          · simp only [Finset.mem_range]
            have hj' : j < B a := Finset.mem_range.mp hj
            omega
          · congr 1
            rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hjpos))]
        refine ⟨M a * 2 ^ j, Finset.mem_union_right _ hprev,
          M a * 2 ^ j, Finset.mem_union_right _ hprev, ?_⟩
        have hjsub : j - 1 + 1 = j := Nat.sub_add_cancel (by omega)
        simpa [hjsub] using shift_step_succ a (j - 1)
  have hbound := additionChainLength_le_card_sub_one
    (S := S) (n := M n) hSpos
    (Finset.mem_union_left _ (hMmem 1 hone))
    (Finset.mem_union_left _ (hMmem n hn)) hStop hstepS
  have hcardU : U.card ≤ ∑ a ∈ A, B a := by
    dsimp [U, shiftSet]
    calc
      (A.biUnion (fun a => (Finset.range (B a)).image
          (fun j => M a * 2 ^ (j + 1)))).card ≤
          ∑ a ∈ A, ((Finset.range (B a)).image
            (fun j => M a * 2 ^ (j + 1))).card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ A, (Finset.range (B a)).card := by
        apply Finset.sum_le_sum
        intro a ha
        exact Finset.card_image_le
      _ = ∑ a ∈ A, B a := by simp
  have hcardS : S.card ≤ E.card + ∑ a ∈ A, B a := by
    dsimp [S, T]
    calc
      (E.image M ∪ U).card ≤ (E.image M).card + U.card := Finset.card_union_le _ _
      _ ≤ E.card + ∑ a ∈ A, B a := by
        exact Nat.add_le_add (Finset.card_image_le) hcardU
  have hEcard : 0 < E.card := Finset.card_pos.mpr ⟨1, hone⟩
  have hcards : S.card - 1 ≤ E.card - 1 + ∑ a ∈ A, B a := by omega
  calc
    additionChainLength (M n) ≤ S.card - 1 := hbound
    _ ≤ E.card - 1 + ∑ a ∈ A, B a := hcards
    _ ≤ n - 1 + (E.card - 1) := by omega

end ScholzStar


namespace ScholzStar

private def exps : Finset ℕ :=
  {1, 2, 4, 8, 16, 17, 32, 64, 128, 256, 512, 1024, 1041, 2082, 4164, 8328, 8345, 12509}

private def anchors : Finset ℕ :=
  {1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1041, 2082, 4164, 8328, 8345}

private def shifts : ℕ → ℕ
  | 1 => 1
  | 2 => 2
  | 4 => 4
  | 8 => 8
  | 16 => 16
  | 32 => 32
  | 64 => 64
  | 128 => 128
  | 256 => 256
  | 512 => 512
  | 1024 => 17
  | 1041 => 1041
  | 2082 => 2082
  | 4164 => 4164
  | 8328 => 17
  | 8345 => 4164
  | _ => 0

/-- The first non-Brauer exponent, with one shared prefix at anchor `16`. -/
theorem mersenne12509_upper : additionChainLength (2 ^ 12509 - 1) ≤ 12525 := by
  have top : ∀ a ∈ anchors, a + shifts a ≤ 12509 := by decide +kernel
  have decomps : ∀ x ∈ exps, x ≠ 1 → ∃ a ∈ anchors, ∃ b ∈ exps,
      b ≤ shifts a ∧ x = a + b := by decide +kernel
  have sub : ∀ a ∈ anchors, a ∈ exps := by decide +kernel
  have bound := shared_anchor_bound 12509 exps anchors shifts
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    sub (fun a ha j hj => by have := top a ha; omega)
    (fun x hx hne => by
      obtain ⟨a, ha, b, hb, h, eq⟩ := decomps x hx hne
      exact ⟨a, b, ha, sub a ha, hb, h, eq⟩) (by decide +kernel)
  have card : exps.card = 18 := by decide +kernel
  rw [card] at bound
  exact bound

end ScholzStar

#print axioms ScholzStar.mersenne12509_upper
