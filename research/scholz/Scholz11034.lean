import FormalConjecturesForMathlib.NumberTheory.AdditionChain

import Mathlib



/-!

Concrete verification for exponent 11034. The upper construction follows Tall,

as detailed below. The lower proof checks the complete depth-15 addition-chain search.

The numbered intermediate lemmas split that search into kernel-checkable subproblems.

-/

/-!
Standalone attribution and scope.

This certificate formalizes the doubled-exponent construction from Amadou Tall,
"The Scholz conjecture on addition chain is true for infinitely many integers
with ℓ(2n) = ℓ(n)", Theorem 3.2:
https://arxiv.org/html/2210.13812

Tall's theorem writes the doubled exponent as
  A = c3(m) * 2^(m+k+4) + c4(m)
with c3(m) = 2^(m+4) + 2^(m+2) + 3 and
c4(m) = 2^(m+3) + 2^(m+2) + 2.
Thus A already equals Tall's doubled exponent; it is not an additional doubling here.
The checked result below is only the unconditional upper bound
  ℓ(2^A - 1) ≤ A + 2*m + k + 10.
It does not assert exponent optimality or ℓ(2n) = ℓ(n).
-/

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


namespace ScholzTall

private lemma sum_union_le (s t : Finset ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      by_cases hsa : a ∈ s
      · have hsat : a ∈ s ∪ t := by simp [hsa]
        have hst : s ∪ insert a t = s ∪ t := by
          ext x
          simp [hsa, ha]
        rw [hst, Finset.sum_insert ha]
        omega
      · have hsat : a ∉ s ∪ t := by simp [hsa, ha]
        have hst : s ∪ insert a t = insert a (s ∪ t) := by
          ext x
          simp [hsa, ha, or_left_comm, or_assoc]
        rw [hst, Finset.sum_insert hsat, Finset.sum_insert ha]
        have := ih
        omega

private lemma sum_image_pow_two (r : ℕ) :
    (∑ i ∈ (Finset.range r).image (fun i => 2 ^ i), i) = 2 ^ r - 1 := by
  classical
  have hinj : Set.InjOn (fun i : ℕ => 2 ^ i) (Finset.range r) := by
    intro a ha b hb hab
    exact Nat.pow_right_injective (by decide) hab
  rw [Finset.sum_image hinj]
  have hsum : ∀ r : ℕ, (∑ i ∈ Finset.range r, 2 ^ i) = 2 ^ r - 1 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [pow_succ]
        omega
  exact hsum r

private lemma sum_image_pow_two_mul (c r : ℕ) (hc : 0 < c) :
    (∑ i ∈ (Finset.range r).image (fun i => c * 2 ^ i), i) =
      c * (2 ^ r - 1) := by
  classical
  have hinj : Set.InjOn (fun i : ℕ => c * 2 ^ i) (Finset.range r) := by
    intro a ha b hb hab
    exact Nat.pow_right_injective (by decide)
      (Nat.mul_left_cancel hc hab)
  rw [Finset.sum_image hinj]
  have hsum : ∀ r : ℕ, (∑ i ∈ Finset.range r, c * 2 ^ i) =
      c * (2 ^ r - 1) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [pow_succ]
        have hpow : 2 ^ r * 2 = 2 ^ r + 2 ^ r := by omega
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, hpow]
        simp only [Nat.mul_add]
        have hd : c ≤ c * 2 ^ r := by
          simpa using Nat.mul_le_mul_left c (Nat.one_le_two_pow)
        omega
  exact hsum r

def c3 (m : ℕ) : ℕ := 2 ^ (m + 4) + 2 ^ (m + 2) + 3

def c4 (m : ℕ) : ℕ := 2 ^ (m + 3) + 2 ^ (m + 2) + 2

def span (m k : ℕ) : ℕ := m + k + 4

def tallDouble (m k : ℕ) : ℕ := c3 m * 2 ^ span m k + c4 m

def powSet (r : ℕ) : Finset ℕ := (Finset.range r).image (fun i => 2 ^ i)

def geomSet (c r : ℕ) : Finset ℕ :=
  (Finset.range (r + 1)).image (fun i => c * 2 ^ i)

def tallExps (m k : ℕ) : Finset ℕ :=
  (powSet (m + 3) ∪
    {2 ^ (m + 2) + 1, 2 ^ (m + 3) + 1, c4 m, c3 m}) ∪
      (geomSet (c3 m) (span m k) ∪ {tallDouble m k})

def tallAnchors (m k : ℕ) : Finset ℕ :=
  (powSet (m + 2) ∪ {2 ^ (m + 2), 2 ^ (m + 2) + 1,
      2 ^ (m + 3) + 1, c4 m}) ∪ geomSet (c3 m) (span m k)

def tallBudget (m k : ℕ) (a : ℕ) : ℕ :=
  if a = 2 ^ (m + 2) then 1
  else if a = 2 ^ (m + 2) + 1 then 2 ^ (m + 2)
  else if a = 2 ^ (m + 3) + 1 then 2 ^ (m + 2) + 1
  else if a = c4 m then 2 ^ (m + 3) + 1
  else if a = c3 m * 2 ^ span m k then c4 m
  else a

private lemma two_pow_pos (r : ℕ) : 0 < (2 : ℕ) ^ r := Nat.two_pow_pos _

private lemma c3_pos (m : ℕ) : 0 < c3 m := by
  dsimp [c3]
  positivity

private lemma c4_pos (m : ℕ) : 0 < c4 m := by
  dsimp [c4]
  positivity

private lemma c4_lt_c3 (m : ℕ) : c4 m < c3 m := by
  dsimp [c3, c4]
  have h₃ : (2 : ℕ) ^ (m + 3) = 2 ^ (m + 2) * 2 := by
    rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]
  have h₄ : (2 : ℕ) ^ (m + 4) = 2 ^ (m + 2) * 4 := by
    rw [show m + 4 = (m + 2) + 2 by omega, pow_add]
    norm_num
  omega

private lemma pow_lt_pow_succ (r : ℕ) : 2 ^ r < (2 : ℕ) ^ (r + 1) := by
  rw [pow_succ]
  have h : 0 < (2 : ℕ) ^ r := two_pow_pos r
  omega

private lemma geom_pos (m k j : ℕ) : 0 < c3 m * 2 ^ j :=
  Nat.mul_pos (c3_pos m) (two_pow_pos j)

private lemma span_pos (m k : ℕ) : 0 < span m k := by
  dsimp [span]
  omega

private lemma tall_p_eq (m : ℕ) : 2 ^ (m + 2) + 1 = 2 ^ (m + 2) + 1 := rfl

private lemma tall_q_eq (m : ℕ) :
    2 ^ (m + 3) + 1 = 2 ^ (m + 2) + (2 ^ (m + 2) + 1) := by
  rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]
  omega

private lemma tall_c4_eq (m : ℕ) :
    c4 m = (2 ^ (m + 3) + 1) + (2 ^ (m + 2) + 1) := by
  dsimp [c4]
  have h : (2 : ℕ) ^ (m + 3) = 2 ^ (m + 2) * 2 := by
    rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]
  omega

private lemma tall_c3_eq (m : ℕ) :
    c3 m = c4 m + (2 ^ (m + 3) + 1) := by
  dsimp [c3, c4]
  have h₃ : (2 : ℕ) ^ (m + 3) = 2 ^ (m + 2) * 2 := by
    rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]
  have h₄ : (2 : ℕ) ^ (m + 4) = 2 ^ (m + 2) * 4 := by
    rw [show m + 4 = (m + 2) + 2 by omega, pow_add]
    norm_num
  omega

private lemma tall_geom_succ (m j : ℕ) :
    c3 m * 2 ^ (j + 1) = c3 m * 2 ^ j + c3 m * 2 ^ j := by
  rw [pow_succ]
  rw [Nat.mul_two]
  rw [Nat.mul_add]

private lemma tall_double_eq (m k : ℕ) :
    tallDouble m k = c3 m * 2 ^ span m k + c4 m := rfl

private lemma pow_elem_le_c3 {m i : ℕ} (hi : i < m + 3) :
    2 ^ i ≤ c3 m := by
  have hi' : i ≤ m + 2 := by omega
  have hp : (2 : ℕ) ^ i ≤ 2 ^ (m + 2) :=
    Nat.pow_le_pow_right (by decide) hi'
  have hbig : (2 : ℕ) ^ (m + 2) ≤ 2 ^ (m + 4) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hc : (2 : ℕ) ^ (m + 2) ≤ c3 m := by
    dsimp [c3]
    exact le_trans hbig (Nat.le_add_right (2 ^ (m + 4)) (2 ^ (m + 2) + 3))
  exact hp.trans hc

private lemma c3_le_target (m k : ℕ) : c3 m ≤ tallDouble m k := by
  dsimp [tallDouble]
  exact le_trans (Nat.le_mul_of_pos_right _ (two_pow_pos _)) (Nat.le_add_right _ _)

private lemma geom_le_last {m k i : ℕ} (hi : i ≤ span m k) :
    c3 m * 2 ^ i ≤ c3 m * 2 ^ span m k := by
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)

private lemma p_le_c3 (m : ℕ) : 2 ^ (m + 2) + 1 ≤ c3 m := by
  rw [tall_c3_eq, tall_c4_eq]
  exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

private lemma q_le_c3 (m : ℕ) : 2 ^ (m + 3) + 1 ≤ c3 m := by
  rw [tall_c3_eq]
  exact Nat.le_add_left _ _

private lemma c4_le_c3 (m : ℕ) : c4 m ≤ c3 m := le_of_lt (c4_lt_c3 m)

private lemma pow_last_lt_p (m : ℕ) : 2 ^ (m + 2) < 2 ^ (m + 2) + 1 := by
  omega

private lemma p_lt_q (m : ℕ) : 2 ^ (m + 2) + 1 < 2 ^ (m + 3) + 1 := by
  rw [tall_q_eq]
  have hp : 0 < 2 ^ (m + 2) := two_pow_pos (m + 2)
  omega

private lemma q_lt_c4 (m : ℕ) : 2 ^ (m + 3) + 1 < c4 m := by
  rw [tall_c4_eq]
  have hp : 0 < 2 ^ (m + 2) + 1 := by positivity
  omega

private lemma c3_lt_geom_last (m k : ℕ) :
    c3 m < c3 m * 2 ^ span m k := by
  have hs : 2 ≤ (2 : ℕ) ^ span m k := by
    have hsp : 1 ≤ span m k := by
      have h := span_pos m k
      omega
    have hpow : (2 : ℕ) ^ 1 ≤ 2 ^ span m k :=
      Nat.pow_le_pow_right (by decide) hsp
    simpa using hpow
  have hc : 0 < c3 m := c3_pos m
  have hmul : c3 m ≤ c3 m * 2 ^ span m k := by
    have h := Nat.mul_le_mul_left (c3 m) (Nat.one_le_two_pow : 1 ≤ (2 : ℕ) ^ span m k)
    simpa using h
  have hne : c3 m ≠ c3 m * 2 ^ span m k := by
    intro heq
    have hcancel : 1 = 2 ^ span m k := by
      apply Nat.mul_left_cancel hc
      simpa using heq
    omega
  exact Nat.lt_of_le_of_ne hmul hne

private lemma pow_last_lt_c3 (m : ℕ) : 2 ^ (m + 2) < c3 m := by
  exact lt_of_lt_of_le (pow_last_lt_p m) (p_le_c3 m)

private lemma budget_small {m k a : ℕ} (ha : a < 2 ^ (m + 2)) :
    tallBudget m k a = a := by
  have hpow : a ≠ 2 ^ (m + 2) := Nat.ne_of_lt ha
  have hp : a ≠ 2 ^ (m + 2) + 1 := by
    intro h
    omega
  have hq : a ≠ 2 ^ (m + 3) + 1 := by
    intro h
    have hlt := p_lt_q m
    omega
  have hc4 : a ≠ c4 m := by
    intro h
    have hbase := pow_last_lt_p m
    have hpq := p_lt_q m
    have hlt := q_lt_c4 m
    omega
  have hg : a ≠ c3 m * 2 ^ span m k := by
    intro h
    have hlt := c3_lt_geom_last m k
    have hc3 := pow_last_lt_c3 m
    omega
  simp [tallBudget, hpow, hp, hq, hc4, hg]

private lemma budget_pow_last (m k : ℕ) :
    tallBudget m k (2 ^ (m + 2)) = 1 := by
  simp [tallBudget]

private lemma budget_p (m k : ℕ) :
    tallBudget m k (2 ^ (m + 2) + 1) = 2 ^ (m + 2) := by
  have hpow : 2 ^ (m + 2) + 1 ≠ 2 ^ (m + 2) := by omega
  have hq : 2 ^ (m + 2) + 1 ≠ 2 ^ (m + 3) + 1 := by
    exact Nat.ne_of_lt (p_lt_q m)
  have hc4 : 2 ^ (m + 2) + 1 ≠ c4 m := by
    exact Nat.ne_of_lt ((p_lt_q m).trans (q_lt_c4 m))
  have hg : 2 ^ (m + 2) + 1 ≠ c3 m * 2 ^ span m k := by
    exact Nat.ne_of_lt ((p_lt_q m).trans ((q_lt_c4 m).trans
      ((c4_lt_c3 m).trans_le (Nat.le_mul_of_pos_right _ (two_pow_pos _)))))
  simp [tallBudget, hpow, hq, hc4, hg]

private lemma budget_q (m k : ℕ) :
    tallBudget m k (2 ^ (m + 3) + 1) = 2 ^ (m + 2) + 1 := by
  have hpow : 2 ^ (m + 3) + 1 ≠ 2 ^ (m + 2) := by
    exact Nat.ne_of_gt (pow_last_lt_p m |>.trans (p_lt_q m))
  have hp : 2 ^ (m + 3) + 1 ≠ 2 ^ (m + 2) + 1 := by
    exact Nat.ne_of_gt (p_lt_q m)
  have hc4 : 2 ^ (m + 3) + 1 ≠ c4 m := by
    exact Nat.ne_of_lt (q_lt_c4 m)
  have hg : 2 ^ (m + 3) + 1 ≠ c3 m * 2 ^ span m k := by
    exact Nat.ne_of_lt (q_lt_c4 m |>.trans ((c4_lt_c3 m).trans_le
      (Nat.le_mul_of_pos_right _ (two_pow_pos _))))
  simp [tallBudget, hpow, hp, hc4, hg]

private lemma budget_c4 (m k : ℕ) :
    tallBudget m k (c4 m) = 2 ^ (m + 3) + 1 := by
  have hpow : c4 m ≠ 2 ^ (m + 2) := by
    exact Nat.ne_of_gt ((pow_last_lt_p m).trans (p_lt_q m) |>.trans (q_lt_c4 m))
  have hp : c4 m ≠ 2 ^ (m + 2) + 1 := by
    exact Nat.ne_of_gt ((p_lt_q m).trans (q_lt_c4 m))
  have hq : c4 m ≠ 2 ^ (m + 3) + 1 := by
    exact Nat.ne_of_gt (q_lt_c4 m)
  have hg : c4 m ≠ c3 m * 2 ^ span m k := by
    exact Nat.ne_of_lt ((c4_lt_c3 m).trans (c3_lt_geom_last m k))
  simp [tallBudget, hpow, hp, hq, hg]

private lemma geom_lower (m i : ℕ) : c4 m < c3 m * 2 ^ i := by
  have hpow : 1 ≤ (2 : ℕ) ^ i := Nat.one_le_two_pow
  have hc : c4 m < c3 m := c4_lt_c3 m
  have hmul : c3 m ≤ c3 m * 2 ^ i := by
    have h := Nat.mul_le_mul_left (c3 m) hpow
    simpa using h
  omega

private lemma geom_before_lt_last {m k i : ℕ} (hi : i < span m k) :
    c3 m * 2 ^ i < c3 m * 2 ^ span m k := by
  exact (geom_le_last (Nat.le_of_lt hi)).lt_of_ne (by
    intro h
    have := Nat.pow_right_injective (by decide) (Nat.mul_left_cancel (c3_pos m) h)
    omega)

private lemma budget_geom_before {m k i : ℕ} (hi : i < span m k) :
    tallBudget m k (c3 m * 2 ^ i) = c3 m * 2 ^ i := by
  have hmul : c3 m ≤ c3 m * 2 ^ i := by
    have h := Nat.mul_le_mul_left (c3 m) (Nat.one_le_two_pow : 1 ≤ (2 : ℕ) ^ i)
    simpa using h
  have hpow : c3 m * 2 ^ i ≠ 2 ^ (m + 2) := by
    exact Nat.ne_of_gt ((pow_last_lt_c3 m).trans_le hmul)
  have hp : c3 m * 2 ^ i ≠ 2 ^ (m + 2) + 1 := by
    exact Nat.ne_of_gt (((p_lt_q m).trans (q_lt_c4 m)).trans
      ((c4_lt_c3 m).trans_le hmul))
  have hq : c3 m * 2 ^ i ≠ 2 ^ (m + 3) + 1 := by
    exact Nat.ne_of_gt (q_lt_c4 m |>.trans ((c4_lt_c3 m).trans_le hmul))
  have hc4 : c3 m * 2 ^ i ≠ c4 m := Nat.ne_of_gt (geom_lower m i)
  have hg : c3 m * 2 ^ i ≠ c3 m * 2 ^ span m k :=
    Nat.ne_of_lt (geom_before_lt_last hi)
  simp [tallBudget, hpow, hp, hq, hc4, hg]

private lemma budget_geom_last (m k : ℕ) :
    tallBudget m k (c3 m * 2 ^ span m k) = c4 m := by
  have hmul : c3 m ≤ c3 m * 2 ^ span m k := by
    have h := Nat.mul_le_mul_left (c3 m)
      (Nat.one_le_two_pow : 1 ≤ (2 : ℕ) ^ span m k)
    simpa using h
  have hpow : c3 m * 2 ^ span m k ≠ 2 ^ (m + 2) := by
    exact Nat.ne_of_gt ((pow_last_lt_c3 m).trans_le hmul)
  have hp : c3 m * 2 ^ span m k ≠ 2 ^ (m + 2) + 1 := by
    exact Nat.ne_of_gt (((p_lt_q m).trans (q_lt_c4 m)).trans
      ((c4_lt_c3 m).trans_le hmul))
  have hq : c3 m * 2 ^ span m k ≠ 2 ^ (m + 3) + 1 := by
    exact Nat.ne_of_gt (q_lt_c4 m |>.trans ((c4_lt_c3 m).trans_le hmul))
  have hc4 : c3 m * 2 ^ span m k ≠ c4 m := Nat.ne_of_gt (geom_lower m (span m k))
  simp [tallBudget, hpow, hp, hq, hc4]

private lemma sum_geom_range (c r : ℕ) (hc : 0 < c) :
    (∑ i ∈ Finset.range r, c * 2 ^ i) = c * (2 ^ r - 1) := by
  classical
  have hinj : Set.InjOn (fun i : ℕ => c * 2 ^ i) (Finset.range r) := by
    intro a ha b hb hab
    exact Nat.pow_right_injective (by decide)
      (Nat.mul_left_cancel hc hab)
  have h := sum_image_pow_two_mul c r hc
  rw [Finset.sum_image hinj] at h
  exact h

theorem tall_double_mersenne_bound (m k : ℕ) (hm : 0 < m) (hk : 3 ≤ k) :
    additionChainLength (2 ^ (tallDouble m k) - 1) ≤
      tallDouble m k + 2 * m + k + 10 := by
  let E := tallExps m k
  let A := tallAnchors m k
  let B := tallBudget m k
  have hEpos : ∀ x ∈ E, 0 < x := by
    intro x hx
    dsimp [E, tallExps] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact two_pow_pos _
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · positivity
        · positivity
        · exact c4_pos m
        · exact c3_pos m
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact geom_pos m k i
      · simp only [Finset.mem_singleton] at hx
        subst x
        dsimp [tallDouble]
        exact Nat.add_pos_right _ (c4_pos m)
  have hone : 1 ∈ E := by
    dsimp [E, tallExps, powSet]
    simp
  have hn : tallDouble m k ∈ E := by
    dsimp [E, tallExps]
    simp
  have hEtop : ∀ x ∈ E, x ≤ tallDouble m k := by
    intro x hx
    dsimp [E, tallExps] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact (pow_elem_le_c3 (Finset.mem_range.mp hi)).trans (c3_le_target m k)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact (p_le_c3 m).trans (c3_le_target m k)
        · exact (q_le_c3 m).trans (c3_le_target m k)
        · exact (c4_le_c3 m).trans (c3_le_target m k)
        · exact c3_le_target m k
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hi' : i ≤ span m k := by
          simp only [Finset.mem_range] at hi
          omega
        exact (geom_le_last hi').trans (Nat.le_add_right _ _)
      · simp only [Finset.mem_singleton] at hx
        exact hx.le
  have hAsub : ∀ a ∈ A, a ∈ E := by
    intro a ha
    dsimp [A, tallAnchors] at ha
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
        apply Finset.mem_union_left _
        apply Finset.mem_union_left _
        apply Finset.mem_image.mpr
        have hi' : i < m + 3 := by
          have hi0 := Finset.mem_range.mp hi
          omega
        exact ⟨i, by simpa using hi', rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · apply Finset.mem_union_left _
          apply Finset.mem_union_left _
          apply Finset.mem_image.mpr
          exact ⟨m + 2, by simp, rfl⟩
        · apply Finset.mem_union_left _
          apply Finset.mem_union_right _
          simp
        · apply Finset.mem_union_left _
          apply Finset.mem_union_right _
          simp
        · apply Finset.mem_union_left _
          apply Finset.mem_union_right _
          simp
    · apply Finset.mem_union_right _
      apply Finset.mem_union_left _
      exact ha
  have hbudgetTop : ∀ a ∈ A, a + B a ≤ tallDouble m k := by
    intro a ha
    change a + tallBudget m k a ≤ tallDouble m k
    dsimp [A, tallAnchors] at ha
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
        have hi0 : i < m + 2 := Finset.mem_range.mp hi
        have hpowlt : (2 : ℕ) ^ i < 2 ^ (m + 2) := by
          exact Nat.pow_lt_pow_right (by decide) hi0
        rw [budget_small hpowlt]
        have hdouble : (2 : ℕ) ^ i + 2 ^ i = 2 ^ (i + 1) := by
          rw [pow_succ]
          omega
        have hi1 : i + 1 ≤ m + 2 := by omega
        have hle : (2 : ℕ) ^ (i + 1) ≤ 2 ^ (m + 2) :=
          Nat.pow_le_pow_right (by decide) hi1
        rw [hdouble]
        exact (hle.trans (le_of_lt (pow_last_lt_c3 m))).trans (c3_le_target m k)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · rw [budget_pow_last]
          exact (p_le_c3 m).trans (c3_le_target m k)
        · rw [budget_p]
          rw [show 2 ^ (m + 2) + 1 + 2 ^ (m + 2) = 2 ^ (m + 3) + 1 by
            calc
              2 ^ (m + 2) + 1 + 2 ^ (m + 2) =
                  2 ^ (m + 2) + (2 ^ (m + 2) + 1) := by omega
              _ = 2 ^ (m + 3) + 1 := (tall_q_eq m).symm]
          exact (q_le_c3 m).trans (c3_le_target m k)
        · rw [budget_q]
          rw [← tall_c4_eq]
          exact (c4_le_c3 m).trans (c3_le_target m k)
        · rw [budget_c4]
          rw [← tall_c3_eq]
          exact c3_le_target m k
    · rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
      have hi0 : i ≤ span m k := by
        simp only [Finset.mem_range] at hi
        omega
      by_cases hlast : i = span m k
      · subst i
        rw [budget_geom_last]
        rfl
      · have hi_lt : i < span m k := by omega
        rw [budget_geom_before hi_lt]
        have hi1 : i + 1 ≤ span m k := by omega
        rw [← tall_geom_succ]
        exact (geom_le_last hi1).trans (Nat.le_add_right _ _)
  have hAtop : ∀ a ∈ A, ∀ j < B a, a + (j + 1) ≤ tallDouble m k := by
    intro a ha j hj
    have h := hbudgetTop a ha
    omega
  have hdecomp : ∀ x ∈ E, x ≠ 1 → ∃ a b : ℕ,
      a ∈ A ∧ a ∈ E ∧ b ∈ E ∧ b ≤ B a ∧ x = a + b := by
    intro x hx hne
    dsimp [E, tallExps] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        cases i with
        | zero => simp at hne
        | succ j =>
          have hj : j < m + 2 := by
            have hi0 := Finset.mem_range.mp hi
            omega
          have hpowlt : (2 : ℕ) ^ j < 2 ^ (m + 2) :=
            Nat.pow_lt_pow_right (by decide) hj
          have haA : 2 ^ j ∈ A := by
            dsimp [A, tallAnchors]
            apply Finset.mem_union_left _
            apply Finset.mem_union_left _
            apply Finset.mem_image.mpr
            exact ⟨j, by simp [hj], rfl⟩
          have hbE : 2 ^ j ∈ E := by
            apply Finset.mem_union_left _
            apply Finset.mem_union_left _
            apply Finset.mem_image.mpr
            exact ⟨j, by simp; omega, rfl⟩
          refine ⟨2 ^ j, 2 ^ j, haA, hAsub _ haA, hbE, ?_, ?_⟩
          · change 2 ^ j ≤ tallBudget m k (2 ^ j)
            rw [budget_small hpowlt]
          · rw [pow_succ]
            omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · have haA : 2 ^ (m + 2) ∈ A := by
            dsimp [A, tallAnchors]
            simp
          refine ⟨2 ^ (m + 2), 1, haA, hAsub _ haA, hone, ?_, rfl⟩
          change 1 ≤ tallBudget m k (2 ^ (m + 2))
          rw [budget_pow_last]
        · have haA : 2 ^ (m + 2) + 1 ∈ A := by
            dsimp [A, tallAnchors]
            simp
          have hbA : 2 ^ (m + 2) ∈ A := by
            dsimp [A, tallAnchors]
            simp
          refine ⟨2 ^ (m + 2) + 1, 2 ^ (m + 2), haA, hAsub _ haA,
            hAsub _ hbA, ?_, ?_⟩
          · change 2 ^ (m + 2) ≤ tallBudget m k (2 ^ (m + 2) + 1)
            rw [budget_p]
          · calc
              2 ^ (m + 3) + 1 = 2 ^ (m + 2) + (2 ^ (m + 2) + 1) := tall_q_eq m
              _ = (2 ^ (m + 2) + 1) + 2 ^ (m + 2) := by omega
        · have haA : 2 ^ (m + 2) + 1 ∈ A := by
            dsimp [A, tallAnchors]
            simp
          have hbA : 2 ^ (m + 2) + 1 ∈ A := haA
          have hqA : 2 ^ (m + 3) + 1 ∈ A := by
            dsimp [A, tallAnchors]
            simp
          refine ⟨2 ^ (m + 3) + 1, 2 ^ (m + 2) + 1, hqA, hAsub _ hqA,
            hAsub _ hbA, ?_, ?_⟩
          · change 2 ^ (m + 2) + 1 ≤ tallBudget m k (2 ^ (m + 3) + 1)
            rw [budget_q]
          · exact tall_c4_eq m
        · have haA : c4 m ∈ A := by
            dsimp [A, tallAnchors]
            simp
          have hbA : 2 ^ (m + 3) + 1 ∈ A := by
            dsimp [A, tallAnchors]
            simp
          refine ⟨c4 m, 2 ^ (m + 3) + 1, haA, hAsub _ haA,
            hAsub _ hbA, ?_, ?_⟩
          · change 2 ^ (m + 3) + 1 ≤ tallBudget m k (c4 m)
            rw [budget_c4]
          · exact tall_c3_eq m
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hi0 : i ≤ span m k := by
          simp only [Finset.mem_range] at hi
          omega
        cases i with
        | zero =>
            have haA : c4 m ∈ A := by
              dsimp [A, tallAnchors]
              simp
            have hbA : 2 ^ (m + 3) + 1 ∈ A := by
              dsimp [A, tallAnchors]
              simp
            refine ⟨c4 m, 2 ^ (m + 3) + 1, haA, hAsub _ haA,
              hAsub _ hbA, ?_, ?_⟩
            · change 2 ^ (m + 3) + 1 ≤ tallBudget m k (c4 m)
              rw [budget_c4]
            · simp
              exact (tall_c3_eq m)
        | succ j =>
            have hj : j < span m k := by omega
            have haA : c3 m * 2 ^ j ∈ A := by
              dsimp [A, tallAnchors]
              apply Finset.mem_union_right _
              apply Finset.mem_image.mpr
              exact ⟨j, by simp; omega, rfl⟩
            refine ⟨c3 m * 2 ^ j, c3 m * 2 ^ j, haA, hAsub _ haA,
              hAsub _ haA, ?_, ?_⟩
            · change c3 m * 2 ^ j ≤ tallBudget m k (c3 m * 2 ^ j)
              rw [budget_geom_before hj]
            · exact tall_geom_succ m j
      · simp only [Finset.mem_singleton] at hx
        subst x
        have haA : c3 m * 2 ^ span m k ∈ A := by
          dsimp [A, tallAnchors]
          apply Finset.mem_union_right _
          apply Finset.mem_image.mpr
          exact ⟨span m k, by simp, rfl⟩
        have hbA : c4 m ∈ A := by
          dsimp [A, tallAnchors]
          simp
        refine ⟨c3 m * 2 ^ span m k, c4 m, haA, hAsub _ haA,
          hAsub _ hbA, ?_, rfl⟩
        change c4 m ≤ tallBudget m k (c3 m * 2 ^ span m k)
        rw [budget_geom_last]
  have hPsum : (∑ a ∈ powSet (m + 2), tallBudget m k a) = 2 ^ (m + 2) - 1 := by
    calc
      (∑ a ∈ powSet (m + 2), tallBudget m k a) =
          ∑ a ∈ powSet (m + 2), a := by
            apply Finset.sum_congr rfl
            intro a ha
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
            have hi0 : i < m + 2 := Finset.mem_range.mp hi
            exact budget_small (Nat.pow_lt_pow_right (by decide) hi0)
      _ = 2 ^ (m + 2) - 1 := sum_image_pow_two (m + 2)
  have hSsum :
      (∑ a ∈ ({2 ^ (m + 2), 2 ^ (m + 2) + 1,
        2 ^ (m + 3) + 1, c4 m} : Finset ℕ), tallBudget m k a) =
        1 + 2 ^ (m + 2) + (2 ^ (m + 2) + 1) + (2 ^ (m + 3) + 1) := by
    have hbase : 2 ^ (m + 2) ∉
        ({2 ^ (m + 2) + 1, 2 ^ (m + 3) + 1, c4 m} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      intro h
      rcases h with h | h | h
      · omega
      · exact (Nat.ne_of_lt (pow_last_lt_p m |>.trans (p_lt_q m))) h
      · exact (Nat.ne_of_lt ((pow_last_lt_p m).trans (p_lt_q m) |>.trans
          (q_lt_c4 m))) h
    have hp : 2 ^ (m + 2) + 1 ∉ ({2 ^ (m + 3) + 1, c4 m} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      intro h
      rcases h with h | h
      · exact (Nat.ne_of_lt (p_lt_q m)) h
      · exact (Nat.ne_of_lt (p_lt_q m |>.trans (q_lt_c4 m))) h
    have hq : 2 ^ (m + 3) + 1 ∉ ({c4 m} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      exact Nat.ne_of_lt (q_lt_c4 m)
    rw [Finset.sum_insert hbase, Finset.sum_insert hp, Finset.sum_insert hq]
    simp only [Finset.sum_singleton]
    rw [budget_pow_last, budget_p, budget_q, budget_c4]
    omega
  have hGsum :
      (∑ a ∈ geomSet (c3 m) (span m k), tallBudget m k a) =
        c3 m * (2 ^ span m k - 1) + c4 m := by
    have hinj : Set.InjOn
        (fun i : ℕ => c3 m * 2 ^ i) (Finset.range (span m k + 1)) := by
      intro a ha b hb hab
      exact Nat.pow_right_injective (by decide)
        (Nat.mul_left_cancel (c3_pos m) hab)
    dsimp [geomSet]
    rw [Finset.sum_image hinj, Finset.sum_range_succ]
    have hbefore :
        (∑ i ∈ Finset.range (span m k), tallBudget m k (c3 m * 2 ^ i)) =
          ∑ i ∈ Finset.range (span m k), c3 m * 2 ^ i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact budget_geom_before (Finset.mem_range.mp hi)
    rw [hbefore, sum_geom_range (c3 m) (span m k) (c3_pos m), budget_geom_last]
  have hcost : ∑ a ∈ A, B a ≤ tallDouble m k - 1 := by
    change (∑ a ∈ tallAnchors m k, tallBudget m k a) ≤ tallDouble m k - 1
    have h1 := sum_union_le
      (powSet (m + 2))
      ({2 ^ (m + 2), 2 ^ (m + 2) + 1, 2 ^ (m + 3) + 1, c4 m} : Finset ℕ)
      (tallBudget m k)
    have h2 := sum_union_le
      (powSet (m + 2) ∪
        ({2 ^ (m + 2), 2 ^ (m + 2) + 1, 2 ^ (m + 3) + 1, c4 m} : Finset ℕ))
      (geomSet (c3 m) (span m k)) (tallBudget m k)
    dsimp [tallAnchors]
    calc
      (∑ a ∈ (powSet (m + 2) ∪
        ({2 ^ (m + 2), 2 ^ (m + 2) + 1, 2 ^ (m + 3) + 1, c4 m} : Finset ℕ)) ∪
        geomSet (c3 m) (span m k), tallBudget m k a) ≤
          (∑ a ∈ powSet (m + 2) ∪
            ({2 ^ (m + 2), 2 ^ (m + 2) + 1, 2 ^ (m + 3) + 1, c4 m} : Finset ℕ),
              tallBudget m k a) +
            ∑ a ∈ geomSet (c3 m) (span m k), tallBudget m k a := h2
      _ ≤ ((∑ a ∈ powSet (m + 2), tallBudget m k a) +
          ∑ a ∈ ({2 ^ (m + 2), 2 ^ (m + 2) + 1, 2 ^ (m + 3) + 1, c4 m} : Finset ℕ),
            tallBudget m k a) +
            ∑ a ∈ geomSet (c3 m) (span m k), tallBudget m k a := by
              have h := Nat.add_le_add_right h1
                (∑ a ∈ geomSet (c3 m) (span m k), tallBudget m k a)
              exact h
      _ = (2 ^ (m + 2) - 1 +
          (1 + 2 ^ (m + 2) + (2 ^ (m + 2) + 1) + (2 ^ (m + 3) + 1))) +
            (c3 m * (2 ^ span m k - 1) + c4 m) := by
              rw [hPsum, hSsum, hGsum]
      _ ≤ tallDouble m k - 1 := by
              dsimp [tallDouble]
              have hpow : 1 ≤ (2 : ℕ) ^ span m k := Nat.one_le_two_pow
              have hprefix :
                  2 ^ (m + 2) - 1 +
                    (1 + 2 ^ (m + 2) + (2 ^ (m + 2) + 1) +
                      (2 ^ (m + 3) + 1)) = c3 m - 1 := by
                rw [tall_c3_eq, tall_c4_eq, tall_q_eq]
                have hbase : 1 ≤ (2 : ℕ) ^ (m + 2) := Nat.one_le_two_pow
                omega
              rw [hprefix]
              rw [Nat.mul_sub_left_distrib]
              simp only [Nat.mul_one]
              have hprod : c3 m ≤ c3 m * 2 ^ span m k := by
                have h := Nat.mul_le_mul_left (c3 m) hpow
                simpa using h
              have hc3pos := c3_pos m
              have hc3 : 1 ≤ c3 m := by omega
              have hsub : c3 m * 2 ^ span m k - c3 m + c3 m =
                  c3 m * 2 ^ span m k := Nat.sub_add_cancel hprod
              omega
  have hcard : E.card ≤ m + span m k + 8 := by
    dsimp [E, tallExps]
    let P : Finset ℕ := powSet (m + 3)
    let S : Finset ℕ :=
      {2 ^ (m + 2) + 1, 2 ^ (m + 3) + 1, c4 m, c3 m}
    let G : Finset ℕ := geomSet (c3 m) (span m k)
    let N : Finset ℕ := {tallDouble m k}
    have hP : P.card ≤ m + 3 := by
      dsimp [P, powSet]
      calc
        ((Finset.range (m + 3)).image (fun i => 2 ^ i)).card ≤
            (Finset.range (m + 3)).card := Finset.card_image_le
        _ = m + 3 := by simp
    have hS : S.card ≤ 4 := by
      dsimp [S]
      exact Finset.card_le_four
    have hG : G.card ≤ span m k + 1 := by
      dsimp [G, geomSet]
      calc
        ((Finset.range (span m k + 1)).image
            (fun i => c3 m * 2 ^ i)).card ≤
            (Finset.range (span m k + 1)).card := Finset.card_image_le
        _ = span m k + 1 := by simp
    have hc3S : c3 m ∈ S := by simp [S]
    have hc3G : c3 m ∈ G := by
      dsimp [G, geomSet]
      apply Finset.mem_image.mpr
      exact ⟨0, by simp, by simp⟩
    have hSpos : 1 ≤ S.card := by
      have h := Finset.card_pos.mpr ⟨c3 m, hc3S⟩
      omega
    have hGpos : 1 ≤ G.card := by
      have h := Finset.card_pos.mpr ⟨c3 m, hc3G⟩
      omega
    have hinter : 1 ≤ (S ∩ G).card := by
      apply Finset.card_pos.mpr
      exact ⟨c3 m, Finset.mem_inter.mpr ⟨hc3S, hc3G⟩⟩
    have hSG : (S ∪ G).card ≤ S.card + G.card - 1 := by
      rw [Finset.card_union]
      omega
    have hSG' : (S ∪ G).card ≤ span m k + 4 := by
      have := hSG
      omega
    have hSGN : ((S ∪ G) ∪ N).card ≤ span m k + 5 := by
      have hN := Finset.card_union_le (S ∪ G) N
      have hNcard : N.card = 1 := by simp [N]
      omega
    have hEassoc :
        (P ∪ S) ∪ (G ∪ N) = P ∪ ((S ∪ G) ∪ N) := by
      ext x
      simp only [Finset.mem_union]
      simp [or_assoc, or_left_comm, or_comm]
    change ((P ∪ S) ∪ (G ∪ N)).card ≤ m + span m k + 8
    rw [hEassoc]
    have hE' := Finset.card_union_le P ((S ∪ G) ∪ N)
    have hcardP : P.card ≤ m + 3 := hP
    have hcardSGN : ((S ∪ G) ∪ N).card ≤ span m k + 5 := hSGN
    omega
  have bound := ScholzStar.shared_anchor_bound (tallDouble m k) E A B
    hEpos hone hn hEtop hAsub hAtop hdecomp hcost
  have hEcard : 1 ≤ E.card := by
    have h := Finset.card_pos.mpr ⟨1, hone⟩
    omega
  have hcard' : E.card - 1 ≤ m + span m k + 7 := by
    omega
  have hN : 1 ≤ tallDouble m k := by
    have h := hEpos (tallDouble m k) hn
    omega
  calc
    additionChainLength (2 ^ (tallDouble m k) - 1) ≤
        tallDouble m k - 1 + (E.card - 1) := bound
    _ ≤ tallDouble m k + 2 * m + k + 10 := by
      dsimp [span] at hcard hcard' ⊢
      omega

end ScholzTall

namespace ScholzTreeLower

private def allowed (target remaining last : ℕ) (y : ℕ) : Bool :=
  (last < y) && (y ≤ 2 * last) && (target ≤ y * 2 ^ remaining)

/-- All possible next additions.  Duplicates are harmless and preserve a
direct witness for the completeness proof. -/
def candidates (target remaining last : ℕ) (c : List ℕ) : List ℕ :=
  ((c.flatMap fun a => c.map fun b => a + b).filter
    (allowed target remaining last)).dedup

private theorem mem_candidates {target remaining last : ℕ} {c : List ℕ} {a b : ℕ}
    (ha : a ∈ c) (hb : b ∈ c) (hallowed : allowed target remaining last (a + b) = true) :
    a + b ∈ candidates target remaining last c := by
  apply List.mem_dedup.mpr
  apply List.mem_filter.mpr
  refine ⟨?_, hallowed⟩
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨a, ha, b, hb, rfl⟩

def search (target : ℕ) : ℕ → List ℕ → Bool
  | _, [] => false
  | 0, c => c.getLast? == some target
  | remaining + 1, c =>
      match c.getLast? with
      | none => false
      | some last =>
          if last == target then true
          else if target ≤ last * 2 ^ (remaining + 1) then
            (candidates target remaining last c).any
              (fun y => search target remaining (c ++ [y]))
          else false

/-- Expose precisely one recursive search layer.  Keeping `candidates` public
lets certificate modules first reduce only this finite list, rather than
normalizing recursive calls while establishing a definitional equality. -/
theorem search_step {target r last : ℕ} {c : List ℕ}
    (hlast : c.getLast? = some last) (hne : last ≠ target)
    (hbound : target ≤ last * 2 ^ (r + 1)) :
    search target (r + 1) c =
      (candidates target r last c).any (fun y => search target r (c ++ [y])) := by
  have hc : c ≠ [] := by
    intro hz
    simp [hz] at hlast
  rw [show r + 1 = Nat.succ r by omega]
  rw [search]
  · rw [hlast]
    simp [hne, hbound]
  · exact hc


private theorem allowed_eq_true {target remaining last y : ℕ} :
    allowed target remaining last y = true ↔
      last < y ∧ y ≤ 2 * last ∧ target ≤ y * 2 ^ remaining := by
  simp [allowed, and_assoc]

private theorem sum_le_two_last {p : List ℕ} {y : ℕ} (hp : p ≠ [])
    (hs : p.Pairwise (· < ·))
    (h : ∃ a ∈ p, ∃ b ∈ p, y = a + b) :
    y ≤ 2 * p.getLast hp := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  have hle : p.getLast hp ≥ a :=
    (hs.imp le_of_lt).rel_getLast ha
  have hle' : p.getLast hp ≥ b :=
    (hs.imp le_of_lt).rel_getLast hb
  omega

private theorem sum_witnesses_prefix {c p q : List ℕ} {y : ℕ}
    (hc : IsAdditionChain c) (hdecomp : c = p ++ y :: q) (hp : p ≠ []) :
    ∃ a ∈ p, ∃ b ∈ p, y = a + b := by
  have hs : (p ++ y :: q).Pairwise (· < ·) := by
    rw [← hdecomp]
    exact hc.2.1
  have hyc : y ∈ c := by
    rw [hdecomp]
    simp
  have hpy : ∀ a ∈ p, a < y := by
    intro a ha
    have htail := (List.pairwise_append.mp hs).2.2 a ha y (by simp)
    exact htail
  have hy1 : y ≠ 1 := by
    intro hy
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil p hp
    have ha1 := hc.one_le_of_mem (by rw [hdecomp]; exact List.mem_append_left _ ha)
    have hay := hpy a ha
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := hc.2.2 y hyc hy1
  have hapos := hc.one_le_of_mem ha
  have hbpos := hc.one_le_of_mem hb
  have hay : a < y := by omega
  have hby : b < y := by omega
  have mem_prefix {z : ℕ} (hz : z ∈ c) (hzy : z < y) : z ∈ p := by
    rw [hdecomp] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · have hyq : (y :: q).Pairwise (· < ·) :=
          (List.pairwise_append.mp hs).2.1
        have hyz := (List.pairwise_cons.mp hyq).1 z hz
        omega
  exact ⟨a, mem_prefix ha hay, b, mem_prefix hb hby, hab⟩

private theorem suffix_doubling {target : ℕ} {c p q : List ℕ}
    (hc : IsAdditionChain c) (hdecomp : c = p ++ q) (hp : p ≠ [])
    (hq : q ≠ []) (hlast : c.getLast? = some target) :
    target ≤ p.getLast hp * 2 ^ q.length := by
  induction q generalizing p with
  | nil => simp at hq
  | cons y q ih =>
    cases q with
    | nil =>
      have hdecomp' : c = p ++ [y] := by simpa using hdecomp
      have hlast' : (p ++ [y]).getLast? = some target := by
        rw [← hdecomp']
        exact hlast
      have hyt : y = target := by
        rw [List.getLast?_eq_some_getLast (h := by simp)] at hlast'
        simpa using Option.some.inj hlast'
      have hs : p.Pairwise (· < ·) := by
        have hsp : (p ++ [y]).Pairwise (· < ·) := by
          rw [← hdecomp']
          exact hc.2.1
        exact (List.pairwise_append.mp hsp).1
      have hy := sum_witnesses_prefix hc hdecomp' hp
      have hnext := sum_le_two_last hp hs hy
      subst target
      simpa [Nat.pow_succ, Nat.mul_comm] using hnext
    | cons z q =>
      have hdecomp' : c = (p ++ [y]) ++ (z :: q) := by
        simpa [List.append_assoc] using hdecomp
      have hp' : p ++ [y] ≠ [] := by simp
      have hq' : z :: q ≠ [] := by simp
      have hi := ih (p := p ++ [y]) hdecomp' hp' hq'
      have hs : p.Pairwise (· < ·) := by
        have hsp : (p ++ y :: z :: q).Pairwise (· < ·) := by
          rw [← hdecomp]
          exact hc.2.1
        exact (List.pairwise_append.mp hsp).1
      have hy := sum_witnesses_prefix hc (by simpa using hdecomp) hp
      have hnext := sum_le_two_last hp hs hy
      have hpow : (p ++ [y]).getLast hp' = y := by
        simp
      rw [hpow] at hi
      calc
        target ≤ y * 2 ^ (z :: q).length := hi
        _ ≤ (2 * p.getLast hp) * 2 ^ (z :: q).length :=
          Nat.mul_le_mul_right _ hnext
        _ = p.getLast hp * 2 ^ (y :: z :: q).length := by
          simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem search_prefix {target remaining : ℕ} {c p q : List ℕ}
    (hc : IsAdditionChain c) (hdecomp : c = p ++ q) (hp : p ≠ [])
    (hq : q ≠ []) (hlen : q.length ≤ remaining)
    (hlast : c.getLast? = some target) :
    search target remaining p = true := by
  induction q generalizing p remaining with
  | nil => simp at hq
  | cons y q ih =>
    cases q with
    | nil =>
      have hdecomp' : c = p ++ [y] := by simpa using hdecomp
      have hlast' : (p ++ [y]).getLast? = some target := by
        rw [← hdecomp']
        exact hlast
      have hyt : y = target := by
        rw [List.getLast?_eq_some_getLast (h := by simp)] at hlast'
        simpa using Option.some.inj hlast'
      have hrem : 1 ≤ remaining := by
        change 1 ≤ remaining at hlen
        exact hlen
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remaining ≠ 0)
      subst remaining
      have hs : (p ++ [y]).Pairwise (· < ·) := by
        rw [← hdecomp']
        exact hc.2.1
      have hlastp : p.getLast? = some (p.getLast hp) :=
        List.getLast?_eq_some_getLast hp
      have hlt : p.getLast hp < y := by
        exact (List.pairwise_append.mp hs).2.2 _ (List.getLast_mem hp) _ (by simp)
      have hsum := sum_witnesses_prefix hc hdecomp' hp
      have hnext := sum_le_two_last hp (List.pairwise_append.mp hs |>.1) hsum
      have hallow : allowed target r (p.getLast hp) y = true := by
        rw [allowed_eq_true]
        refine ⟨hlt, ?_, ?_⟩
        · simpa [Nat.mul_comm] using hnext
        · subst target
          exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      have hany : (candidates target r (p.getLast hp) p).any
          (fun z => search target r (p ++ [z])) = true := by
        rw [List.any_eq_true]
        refine ⟨y, ?_, ?_⟩
        · obtain ⟨a, ha, b, hb, hab⟩ := hsum
          rw [hab]
          exact mem_candidates ha hb (by simpa [hab] using hallow)
        · have hsearch : search target r (p ++ [y]) = true := by
            rw [← hyt]
            cases r <;> simp [search]
          exact hsearch
      have hroot : target ≤ p.getLast hp * 2 ^ (r + 1) := by
        calc
          target = y := hyt.symm
          _ ≤ 2 * p.getLast hp := hnext
          _ = p.getLast hp * 2 := by ac_rfl
          _ ≤ p.getLast hp * 2 ^ (r + 1) := by
            have hpow : 2 ^ 1 ≤ 2 ^ (r + 1) :=
              Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
            exact Nat.mul_le_mul_left (p.getLast hp) hpow
      rw [show search target (r + 1) p =
          (if p.getLast hp == target then true else
            if target ≤ p.getLast hp * 2 ^ (r + 1) then
              (candidates target r (p.getLast hp) p).any
                (fun z => search target r (p ++ [z]))
            else false) by simp [search, hlastp]]
      simp [hroot, hany]
    | cons z q =>
      have hrem : 2 ≤ remaining := by
        change (z :: q).length + 1 ≤ remaining at hlen
        have hqpos : 1 ≤ (z :: q).length := by simp
        omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remaining ≠ 0)
      subst remaining
      have hdecomp' : c = (p ++ [y]) ++ (z :: q) := by
        simpa [List.append_assoc] using hdecomp
      have hp' : p ++ [y] ≠ [] := by simp
      have hq' : z :: q ≠ [] := by simp
      have hlen' : (z :: q).length ≤ r := by
        change (z :: q).length + 1 ≤ r + 1 at hlen
        omega
      have hi := ih (p := p ++ [y]) (remaining := r) hdecomp' hp' hq' hlen'
      have hs : (p ++ y :: z :: q).Pairwise (· < ·) := by
        rw [← hdecomp]
        exact hc.2.1
      have hlastp : p.getLast? = some (p.getLast hp) :=
        List.getLast?_eq_some_getLast hp
      have hlt : p.getLast hp < y := by
        exact (List.pairwise_append.mp hs).2.2 _ (List.getLast_mem hp) _ (by simp)
      have hsum := sum_witnesses_prefix hc (by simpa using hdecomp) hp
      have hnext := sum_le_two_last hp (List.pairwise_append.mp hs |>.1) hsum
      have hreach' := suffix_doubling hc hdecomp' hp' hq' hlast
      have hreach : target ≤ y * 2 ^ (z :: q).length := by
        simpa using hreach'
      have hpow : 2 ^ (z :: q).length ≤ 2 ^ r :=
        Nat.pow_le_pow_right (by omega) hlen'
      have hreachr : target ≤ y * 2 ^ r :=
        hreach.trans (Nat.mul_le_mul_left y hpow)
      have hallow : allowed target r (p.getLast hp) y = true := by
        rw [allowed_eq_true]
        exact ⟨hlt, by simpa [Nat.mul_comm] using hnext, hreachr⟩
      have hany : (candidates target r (p.getLast hp) p).any
          (fun z => search target r (p ++ [z])) = true := by
        rw [List.any_eq_true]
        refine ⟨y, ?_, ?_⟩
        · obtain ⟨a, ha, b, hb, hab⟩ := hsum
          rw [hab]
          exact mem_candidates ha hb (by simpa [hab] using hallow)
        · exact hi
      have hroot : target ≤ p.getLast hp * 2 ^ (r + 1) := by
        calc
          target ≤ y * 2 ^ r := hreachr
          _ ≤ (2 * p.getLast hp) * 2 ^ r := Nat.mul_le_mul_right _ hnext
          _ = p.getLast hp * 2 ^ (r + 1) := by
            simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      simp [search, hlastp, hroot, hany]

private def consecutiveChain (n : ℕ) : List ℕ :=
  (List.range n).map Nat.succ

private theorem consecutiveChain_ok {n : ℕ} (hn : 0 < n) :
    IsAdditionChain (consecutiveChain n) := by
  have hm (a : ℕ) : a ∈ consecutiveChain n ↔ 1 ≤ a ∧ a ≤ n := by
    simp only [consecutiveChain, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · rintro ⟨ha, han⟩
      exact ⟨a - 1, by omega, by omega⟩
  refine ⟨?_, List.pairwise_map.mpr
    (List.pairwise_lt_range.imp Nat.succ_lt_succ), ?_⟩
  · cases n with
    | zero => omega
    | succ n => simp [consecutiveChain, List.range_succ_eq_map]
  · intro x hx hx1
    have hx' := (hm x).mp hx
    exact ⟨1, (hm _).mpr (by omega), x - 1, (hm _).mpr (by omega), by omega⟩

private theorem consecutiveChain_last {n : ℕ} (hn : 0 < n) :
    (consecutiveChain n).getLast? = some n := by
  cases n with
  | zero => omega
  | succ k => simp [consecutiveChain, List.range_succ]

theorem false_search_lower {n r : ℕ} (hn : 1 < n)
    (hsearch : search n r [1] = false) :
    r < additionChainLength n := by
  by_contra hnot
  have hle : additionChainLength n ≤ r := by omega
  have hnpos : 0 < n := by omega
  have hne : (additionChainSteps n).Nonempty := by
    apply additionChainSteps_nonempty (n := n) (r := n - 1) (consecutiveChain n)
      (consecutiveChain_ok hnpos) (consecutiveChain_last hnpos)
    simp [consecutiveChain]
    omega
  obtain ⟨c, hc, hlast, hlen⟩ := Nat.sInf_mem hne
  cases c with
  | nil => simp at hlast
  | cons a t =>
    have ha : a = 1 := by simpa using hc.1
    subst a
    have htne : t ≠ [] := by
      intro ht
      subst t
      simp at hlast
      omega
    have htlen : t.length ≤ r := by
      rw [← additionChainLength_eq_sInf] at hlen
      simp only [List.length_cons] at hlen
      omega
    have hs := search_prefix (target := n) (remaining := r)
      (c := 1 :: t) (p := [1]) (q := t) hc (by simp) (by simp) htne htlen hlast
    rw [hsearch] at hs
    simp at hs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem search_701_false : search 701 10 [1] = false := by decide +kernel

theorem lower_701 : 10 < additionChainLength 701 :=
  false_search_lower (by decide) search_701_false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem search_743_false : search 743 10 [1] = false := by decide +kernel

theorem lower_743 : 10 < additionChainLength 743 :=
  false_search_lower (by decide) search_743_false


end ScholzTreeLower

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_4 : search 11034 12 [1, 2, 3, 4] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_6 : search 11034 11 [1, 2, 3, 5, 6] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_7 : search 11034 11 [1, 2, 3, 5, 7] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_8 : search 11034 11 [1, 2, 3, 5, 8] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_10_11 : search 11034 10 [1, 2, 3, 5, 10, 11] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_10_12 : search 11034 10 [1, 2, 3, 5, 10, 12] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_10_13 : search 11034 10 [1, 2, 3, 5, 10, 13] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_10_15 : search 11034 10 [1, 2, 3, 5, 10, 15] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_10_20_22 : search 11034 9 [1, 2, 3, 5, 10, 20, 22] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_10_20_23 : search 11034 9 [1, 2, 3, 5, 10, 20, 23] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_10_20_25 : search 11034 9 [1, 2, 3, 5, 10, 20, 25] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_10_20_30 : search 11034 9 [1, 2, 3, 5, 10, 20, 30] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_10_20_40_45 : search 11034 8 [1, 2, 3, 5, 10, 20, 40, 45] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_10_20_40_50 : search 11034 8 [1, 2, 3, 5, 10, 20, 40, 50] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_10_20_40_60 : search 11034 8 [1, 2, 3, 5, 10, 20, 40, 60] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_5_10_20_40_80 : search 11034 8 [1, 2, 3, 5, 10, 20, 40, 80] = false := by decide +kernel

private theorem N_1_2_3_5_10_20_40_candidates :
    candidates 11034 8 40 [1, 2, 3, 5, 10, 20, 40] = [45, 50, 60, 80] := by decide
theorem N_1_2_3_5_10_20_40 : search 11034 9 [1, 2, 3, 5, 10, 20, 40] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 40)
    (c := [1, 2, 3, 5, 10, 20, 40]) (by decide) (by decide) (by decide), N_1_2_3_5_10_20_40_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3, 5, 10, 20, 40] ++ [45] = [1, 2, 3, 5, 10, 20, 40, 45] by rfl,
    show [1, 2, 3, 5, 10, 20, 40] ++ [50] = [1, 2, 3, 5, 10, 20, 40, 50] by rfl,
    show [1, 2, 3, 5, 10, 20, 40] ++ [60] = [1, 2, 3, 5, 10, 20, 40, 60] by rfl,
    show [1, 2, 3, 5, 10, 20, 40] ++ [80] = [1, 2, 3, 5, 10, 20, 40, 80] by rfl,
    N_1_2_3_5_10_20_40_45, N_1_2_3_5_10_20_40_50, N_1_2_3_5_10_20_40_60, N_1_2_3_5_10_20_40_80]
  rfl

private theorem N_1_2_3_5_10_20_candidates :
    candidates 11034 9 20 [1, 2, 3, 5, 10, 20] = [22, 23, 25, 30, 40] := by decide
theorem N_1_2_3_5_10_20 : search 11034 10 [1, 2, 3, 5, 10, 20] = false := by
  rw [search_step (target := 11034) (r := 9) (last := 20)
    (c := [1, 2, 3, 5, 10, 20]) (by decide) (by decide) (by decide), N_1_2_3_5_10_20_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3, 5, 10, 20] ++ [22] = [1, 2, 3, 5, 10, 20, 22] by rfl,
    show [1, 2, 3, 5, 10, 20] ++ [23] = [1, 2, 3, 5, 10, 20, 23] by rfl,
    show [1, 2, 3, 5, 10, 20] ++ [25] = [1, 2, 3, 5, 10, 20, 25] by rfl,
    show [1, 2, 3, 5, 10, 20] ++ [30] = [1, 2, 3, 5, 10, 20, 30] by rfl,
    show [1, 2, 3, 5, 10, 20] ++ [40] = [1, 2, 3, 5, 10, 20, 40] by rfl,
    N_1_2_3_5_10_20_22, N_1_2_3_5_10_20_23, N_1_2_3_5_10_20_25, N_1_2_3_5_10_20_30, N_1_2_3_5_10_20_40]
  rfl

private theorem N_1_2_3_5_10_candidates :
    candidates 11034 10 10 [1, 2, 3, 5, 10] = [11, 12, 13, 15, 20] := by decide
theorem N_1_2_3_5_10 : search 11034 11 [1, 2, 3, 5, 10] = false := by
  rw [search_step (target := 11034) (r := 10) (last := 10)
    (c := [1, 2, 3, 5, 10]) (by decide) (by decide) (by decide), N_1_2_3_5_10_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3, 5, 10] ++ [11] = [1, 2, 3, 5, 10, 11] by rfl,
    show [1, 2, 3, 5, 10] ++ [12] = [1, 2, 3, 5, 10, 12] by rfl,
    show [1, 2, 3, 5, 10] ++ [13] = [1, 2, 3, 5, 10, 13] by rfl,
    show [1, 2, 3, 5, 10] ++ [15] = [1, 2, 3, 5, 10, 15] by rfl,
    show [1, 2, 3, 5, 10] ++ [20] = [1, 2, 3, 5, 10, 20] by rfl,
    N_1_2_3_5_10_11, N_1_2_3_5_10_12, N_1_2_3_5_10_13, N_1_2_3_5_10_15, N_1_2_3_5_10_20]
  rfl

private theorem N_1_2_3_5_candidates :
    candidates 11034 11 5 [1, 2, 3, 5] = [6, 7, 8, 10] := by decide
theorem N_1_2_3_5 : search 11034 12 [1, 2, 3, 5] = false := by
  rw [search_step (target := 11034) (r := 11) (last := 5)
    (c := [1, 2, 3, 5]) (by decide) (by decide) (by decide), N_1_2_3_5_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3, 5] ++ [6] = [1, 2, 3, 5, 6] by rfl,
    show [1, 2, 3, 5] ++ [7] = [1, 2, 3, 5, 7] by rfl,
    show [1, 2, 3, 5] ++ [8] = [1, 2, 3, 5, 8] by rfl,
    show [1, 2, 3, 5] ++ [10] = [1, 2, 3, 5, 10] by rfl,
    N_1_2_3_5_6, N_1_2_3_5_7, N_1_2_3_5_8, N_1_2_3_5_10]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_7 : search 11034 11 [1, 2, 3, 6, 7] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_8 : search 11034 11 [1, 2, 3, 6, 8] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_9_11 : search 11034 10 [1, 2, 3, 6, 9, 11] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_9_12 : search 11034 10 [1, 2, 3, 6, 9, 12] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_9_15 : search 11034 10 [1, 2, 3, 6, 9, 15] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_9_18 : search 11034 10 [1, 2, 3, 6, 9, 18] = false := by decide +kernel

private theorem N_1_2_3_6_9_candidates :
    candidates 11034 10 9 [1, 2, 3, 6, 9] = [11, 12, 15, 18] := by decide
theorem N_1_2_3_6_9 : search 11034 11 [1, 2, 3, 6, 9] = false := by
  rw [search_step (target := 11034) (r := 10) (last := 9)
    (c := [1, 2, 3, 6, 9]) (by decide) (by decide) (by decide), N_1_2_3_6_9_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3, 6, 9] ++ [11] = [1, 2, 3, 6, 9, 11] by rfl,
    show [1, 2, 3, 6, 9] ++ [12] = [1, 2, 3, 6, 9, 12] by rfl,
    show [1, 2, 3, 6, 9] ++ [15] = [1, 2, 3, 6, 9, 15] by rfl,
    show [1, 2, 3, 6, 9] ++ [18] = [1, 2, 3, 6, 9, 18] by rfl,
    N_1_2_3_6_9_11, N_1_2_3_6_9_12, N_1_2_3_6_9_15, N_1_2_3_6_9_18]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_13 : search 11034 10 [1, 2, 3, 6, 12, 13] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_14 : search 11034 10 [1, 2, 3, 6, 12, 14] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_15 : search 11034 10 [1, 2, 3, 6, 12, 15] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_18 : search 11034 10 [1, 2, 3, 6, 12, 18] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_25 : search 11034 9 [1, 2, 3, 6, 12, 24, 25] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_26 : search 11034 9 [1, 2, 3, 6, 12, 24, 26] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_27 : search 11034 9 [1, 2, 3, 6, 12, 24, 27] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_30 : search 11034 9 [1, 2, 3, 6, 12, 24, 30] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_36 : search 11034 9 [1, 2, 3, 6, 12, 24, 36] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_49 : search 11034 8 [1, 2, 3, 6, 12, 24, 48, 49] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_50 : search 11034 8 [1, 2, 3, 6, 12, 24, 48, 50] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_51 : search 11034 8 [1, 2, 3, 6, 12, 24, 48, 51] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_54 : search 11034 8 [1, 2, 3, 6, 12, 24, 48, 54] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_60 : search 11034 8 [1, 2, 3, 6, 12, 24, 48, 60] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_72 : search 11034 8 [1, 2, 3, 6, 12, 24, 48, 72] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_97 : search 11034 7 [1, 2, 3, 6, 12, 24, 48, 96, 97] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_98 : search 11034 7 [1, 2, 3, 6, 12, 24, 48, 96, 98] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_99 : search 11034 7 [1, 2, 3, 6, 12, 24, 48, 96, 99] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_102 : search 11034 7 [1, 2, 3, 6, 12, 24, 48, 96, 102] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_108 : search 11034 7 [1, 2, 3, 6, 12, 24, 48, 96, 108] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_120 : search 11034 7 [1, 2, 3, 6, 12, 24, 48, 96, 120] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_144 : search 11034 7 [1, 2, 3, 6, 12, 24, 48, 96, 144] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_193 : search 11034 6 [1, 2, 3, 6, 12, 24, 48, 96, 192, 193] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_194 : search 11034 6 [1, 2, 3, 6, 12, 24, 48, 96, 192, 194] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_195 : search 11034 6 [1, 2, 3, 6, 12, 24, 48, 96, 192, 195] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_198 : search 11034 6 [1, 2, 3, 6, 12, 24, 48, 96, 192, 198] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_204 : search 11034 6 [1, 2, 3, 6, 12, 24, 48, 96, 192, 204] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_216 : search 11034 6 [1, 2, 3, 6, 12, 24, 48, 96, 192, 216] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_240 : search 11034 6 [1, 2, 3, 6, 12, 24, 48, 96, 192, 240] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_288 : search 11034 6 [1, 2, 3, 6, 12, 24, 48, 96, 192, 288] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_385 : search 11034 5 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 385] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_386 : search 11034 5 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 386] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_387 : search 11034 5 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 387] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_390 : search 11034 5 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 390] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_396 : search 11034 5 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 396] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_408 : search 11034 5 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 408] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_432 : search 11034 5 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 432] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_480 : search 11034 5 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 480] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_576 : search 11034 5 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 576] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_769 : search 11034 4 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 769] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_770 : search 11034 4 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 770] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_771 : search 11034 4 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 771] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_774 : search 11034 4 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 774] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_780 : search 11034 4 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 780] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_792 : search 11034 4 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 792] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_816 : search 11034 4 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 816] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_864 : search 11034 4 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 864] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_960 : search 11034 4 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 960] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_1152 : search 11034 4 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1152] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_1536_1537 : search 11034 3 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1537] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_1536_1538 : search 11034 3 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1538] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_1536_1539 : search 11034 3 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1539] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_1536_1542 : search 11034 3 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1542] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_1536_1548 : search 11034 3 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1548] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_1536_1560 : search 11034 3 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1560] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_1536_1584 : search 11034 3 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1584] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_1536_1632 : search 11034 3 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1632] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_1536_1728 : search 11034 3 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1728] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_1536_1920 : search 11034 3 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1920] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_1536_2304 : search 11034 3 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 2304] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_3_6_12_24_48_96_192_384_768_1536_3072 : search 11034 3 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 3072] = false := by decide +kernel

private theorem N_1_2_3_6_12_24_48_96_192_384_768_1536_candidates :
    candidates 11034 3 1536 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] = [1537, 1538, 1539, 1542, 1548, 1560, 1584, 1632, 1728, 1920, 2304, 3072] := by decide
theorem N_1_2_3_6_12_24_48_96_192_384_768_1536 : search 11034 4 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] = false := by
  rw [search_step (target := 11034) (r := 3) (last := 1536)
    (c := [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536]) (by decide) (by decide) (by decide), N_1_2_3_6_12_24_48_96_192_384_768_1536_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1537] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1537] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1538] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1538] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1539] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1539] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1542] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1542] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1548] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1548] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1560] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1560] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1584] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1584] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1632] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1632] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1728] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1728] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1920] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1920] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [2304] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 2304] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [3072] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 3072] by rfl,
    N_1_2_3_6_12_24_48_96_192_384_768_1536_1537, N_1_2_3_6_12_24_48_96_192_384_768_1536_1538, N_1_2_3_6_12_24_48_96_192_384_768_1536_1539, N_1_2_3_6_12_24_48_96_192_384_768_1536_1542, N_1_2_3_6_12_24_48_96_192_384_768_1536_1548, N_1_2_3_6_12_24_48_96_192_384_768_1536_1560, N_1_2_3_6_12_24_48_96_192_384_768_1536_1584, N_1_2_3_6_12_24_48_96_192_384_768_1536_1632, N_1_2_3_6_12_24_48_96_192_384_768_1536_1728, N_1_2_3_6_12_24_48_96_192_384_768_1536_1920, N_1_2_3_6_12_24_48_96_192_384_768_1536_2304, N_1_2_3_6_12_24_48_96_192_384_768_1536_3072]
  rfl

private theorem N_1_2_3_6_12_24_48_96_192_384_768_candidates :
    candidates 11034 4 768 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768] = [769, 770, 771, 774, 780, 792, 816, 864, 960, 1152, 1536] := by decide
theorem N_1_2_3_6_12_24_48_96_192_384_768 : search 11034 5 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768] = false := by
  rw [search_step (target := 11034) (r := 4) (last := 768)
    (c := [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768]) (by decide) (by decide) (by decide), N_1_2_3_6_12_24_48_96_192_384_768_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768] ++ [769] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 769] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768] ++ [770] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 770] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768] ++ [771] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 771] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768] ++ [774] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 774] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768] ++ [780] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 780] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768] ++ [792] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 792] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768] ++ [816] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 816] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768] ++ [864] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 864] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768] ++ [960] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 960] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768] ++ [1152] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1152] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768] ++ [1536] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] by rfl,
    N_1_2_3_6_12_24_48_96_192_384_768_769, N_1_2_3_6_12_24_48_96_192_384_768_770, N_1_2_3_6_12_24_48_96_192_384_768_771, N_1_2_3_6_12_24_48_96_192_384_768_774, N_1_2_3_6_12_24_48_96_192_384_768_780, N_1_2_3_6_12_24_48_96_192_384_768_792, N_1_2_3_6_12_24_48_96_192_384_768_816, N_1_2_3_6_12_24_48_96_192_384_768_864, N_1_2_3_6_12_24_48_96_192_384_768_960, N_1_2_3_6_12_24_48_96_192_384_768_1152, N_1_2_3_6_12_24_48_96_192_384_768_1536]
  rfl

private theorem N_1_2_3_6_12_24_48_96_192_384_candidates :
    candidates 11034 5 384 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384] = [385, 386, 387, 390, 396, 408, 432, 480, 576, 768] := by decide
theorem N_1_2_3_6_12_24_48_96_192_384 : search 11034 6 [1, 2, 3, 6, 12, 24, 48, 96, 192, 384] = false := by
  rw [search_step (target := 11034) (r := 5) (last := 384)
    (c := [1, 2, 3, 6, 12, 24, 48, 96, 192, 384]) (by decide) (by decide) (by decide), N_1_2_3_6_12_24_48_96_192_384_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384] ++ [385] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 385] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384] ++ [386] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 386] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384] ++ [387] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 387] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384] ++ [390] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 390] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384] ++ [396] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 396] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384] ++ [408] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 408] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384] ++ [432] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 432] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384] ++ [480] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 480] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384] ++ [576] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 576] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192, 384] ++ [768] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384, 768] by rfl,
    N_1_2_3_6_12_24_48_96_192_384_385, N_1_2_3_6_12_24_48_96_192_384_386, N_1_2_3_6_12_24_48_96_192_384_387, N_1_2_3_6_12_24_48_96_192_384_390, N_1_2_3_6_12_24_48_96_192_384_396, N_1_2_3_6_12_24_48_96_192_384_408, N_1_2_3_6_12_24_48_96_192_384_432, N_1_2_3_6_12_24_48_96_192_384_480, N_1_2_3_6_12_24_48_96_192_384_576, N_1_2_3_6_12_24_48_96_192_384_768]
  rfl

private theorem N_1_2_3_6_12_24_48_96_192_candidates :
    candidates 11034 6 192 [1, 2, 3, 6, 12, 24, 48, 96, 192] = [193, 194, 195, 198, 204, 216, 240, 288, 384] := by decide
theorem N_1_2_3_6_12_24_48_96_192 : search 11034 7 [1, 2, 3, 6, 12, 24, 48, 96, 192] = false := by
  rw [search_step (target := 11034) (r := 6) (last := 192)
    (c := [1, 2, 3, 6, 12, 24, 48, 96, 192]) (by decide) (by decide) (by decide), N_1_2_3_6_12_24_48_96_192_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3, 6, 12, 24, 48, 96, 192] ++ [193] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 193] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192] ++ [194] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 194] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192] ++ [195] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 195] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192] ++ [198] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 198] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192] ++ [204] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 204] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192] ++ [216] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 216] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192] ++ [240] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 240] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192] ++ [288] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 288] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96, 192] ++ [384] = [1, 2, 3, 6, 12, 24, 48, 96, 192, 384] by rfl,
    N_1_2_3_6_12_24_48_96_192_193, N_1_2_3_6_12_24_48_96_192_194, N_1_2_3_6_12_24_48_96_192_195, N_1_2_3_6_12_24_48_96_192_198, N_1_2_3_6_12_24_48_96_192_204, N_1_2_3_6_12_24_48_96_192_216, N_1_2_3_6_12_24_48_96_192_240, N_1_2_3_6_12_24_48_96_192_288, N_1_2_3_6_12_24_48_96_192_384]
  rfl

private theorem N_1_2_3_6_12_24_48_96_candidates :
    candidates 11034 7 96 [1, 2, 3, 6, 12, 24, 48, 96] = [97, 98, 99, 102, 108, 120, 144, 192] := by decide
theorem N_1_2_3_6_12_24_48_96 : search 11034 8 [1, 2, 3, 6, 12, 24, 48, 96] = false := by
  rw [search_step (target := 11034) (r := 7) (last := 96)
    (c := [1, 2, 3, 6, 12, 24, 48, 96]) (by decide) (by decide) (by decide), N_1_2_3_6_12_24_48_96_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3, 6, 12, 24, 48, 96] ++ [97] = [1, 2, 3, 6, 12, 24, 48, 96, 97] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96] ++ [98] = [1, 2, 3, 6, 12, 24, 48, 96, 98] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96] ++ [99] = [1, 2, 3, 6, 12, 24, 48, 96, 99] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96] ++ [102] = [1, 2, 3, 6, 12, 24, 48, 96, 102] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96] ++ [108] = [1, 2, 3, 6, 12, 24, 48, 96, 108] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96] ++ [120] = [1, 2, 3, 6, 12, 24, 48, 96, 120] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96] ++ [144] = [1, 2, 3, 6, 12, 24, 48, 96, 144] by rfl,
    show [1, 2, 3, 6, 12, 24, 48, 96] ++ [192] = [1, 2, 3, 6, 12, 24, 48, 96, 192] by rfl,
    N_1_2_3_6_12_24_48_96_97, N_1_2_3_6_12_24_48_96_98, N_1_2_3_6_12_24_48_96_99, N_1_2_3_6_12_24_48_96_102, N_1_2_3_6_12_24_48_96_108, N_1_2_3_6_12_24_48_96_120, N_1_2_3_6_12_24_48_96_144, N_1_2_3_6_12_24_48_96_192]
  rfl

private theorem N_1_2_3_6_12_24_48_candidates :
    candidates 11034 8 48 [1, 2, 3, 6, 12, 24, 48] = [49, 50, 51, 54, 60, 72, 96] := by decide
theorem N_1_2_3_6_12_24_48 : search 11034 9 [1, 2, 3, 6, 12, 24, 48] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 48)
    (c := [1, 2, 3, 6, 12, 24, 48]) (by decide) (by decide) (by decide), N_1_2_3_6_12_24_48_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3, 6, 12, 24, 48] ++ [49] = [1, 2, 3, 6, 12, 24, 48, 49] by rfl,
    show [1, 2, 3, 6, 12, 24, 48] ++ [50] = [1, 2, 3, 6, 12, 24, 48, 50] by rfl,
    show [1, 2, 3, 6, 12, 24, 48] ++ [51] = [1, 2, 3, 6, 12, 24, 48, 51] by rfl,
    show [1, 2, 3, 6, 12, 24, 48] ++ [54] = [1, 2, 3, 6, 12, 24, 48, 54] by rfl,
    show [1, 2, 3, 6, 12, 24, 48] ++ [60] = [1, 2, 3, 6, 12, 24, 48, 60] by rfl,
    show [1, 2, 3, 6, 12, 24, 48] ++ [72] = [1, 2, 3, 6, 12, 24, 48, 72] by rfl,
    show [1, 2, 3, 6, 12, 24, 48] ++ [96] = [1, 2, 3, 6, 12, 24, 48, 96] by rfl,
    N_1_2_3_6_12_24_48_49, N_1_2_3_6_12_24_48_50, N_1_2_3_6_12_24_48_51, N_1_2_3_6_12_24_48_54, N_1_2_3_6_12_24_48_60, N_1_2_3_6_12_24_48_72, N_1_2_3_6_12_24_48_96]
  rfl

private theorem N_1_2_3_6_12_24_candidates :
    candidates 11034 9 24 [1, 2, 3, 6, 12, 24] = [25, 26, 27, 30, 36, 48] := by decide
theorem N_1_2_3_6_12_24 : search 11034 10 [1, 2, 3, 6, 12, 24] = false := by
  rw [search_step (target := 11034) (r := 9) (last := 24)
    (c := [1, 2, 3, 6, 12, 24]) (by decide) (by decide) (by decide), N_1_2_3_6_12_24_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3, 6, 12, 24] ++ [25] = [1, 2, 3, 6, 12, 24, 25] by rfl,
    show [1, 2, 3, 6, 12, 24] ++ [26] = [1, 2, 3, 6, 12, 24, 26] by rfl,
    show [1, 2, 3, 6, 12, 24] ++ [27] = [1, 2, 3, 6, 12, 24, 27] by rfl,
    show [1, 2, 3, 6, 12, 24] ++ [30] = [1, 2, 3, 6, 12, 24, 30] by rfl,
    show [1, 2, 3, 6, 12, 24] ++ [36] = [1, 2, 3, 6, 12, 24, 36] by rfl,
    show [1, 2, 3, 6, 12, 24] ++ [48] = [1, 2, 3, 6, 12, 24, 48] by rfl,
    N_1_2_3_6_12_24_25, N_1_2_3_6_12_24_26, N_1_2_3_6_12_24_27, N_1_2_3_6_12_24_30, N_1_2_3_6_12_24_36, N_1_2_3_6_12_24_48]
  rfl

private theorem N_1_2_3_6_12_candidates :
    candidates 11034 10 12 [1, 2, 3, 6, 12] = [13, 14, 15, 18, 24] := by decide
theorem N_1_2_3_6_12 : search 11034 11 [1, 2, 3, 6, 12] = false := by
  rw [search_step (target := 11034) (r := 10) (last := 12)
    (c := [1, 2, 3, 6, 12]) (by decide) (by decide) (by decide), N_1_2_3_6_12_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3, 6, 12] ++ [13] = [1, 2, 3, 6, 12, 13] by rfl,
    show [1, 2, 3, 6, 12] ++ [14] = [1, 2, 3, 6, 12, 14] by rfl,
    show [1, 2, 3, 6, 12] ++ [15] = [1, 2, 3, 6, 12, 15] by rfl,
    show [1, 2, 3, 6, 12] ++ [18] = [1, 2, 3, 6, 12, 18] by rfl,
    show [1, 2, 3, 6, 12] ++ [24] = [1, 2, 3, 6, 12, 24] by rfl,
    N_1_2_3_6_12_13, N_1_2_3_6_12_14, N_1_2_3_6_12_15, N_1_2_3_6_12_18, N_1_2_3_6_12_24]
  rfl

private theorem N_1_2_3_6_candidates :
    candidates 11034 11 6 [1, 2, 3, 6] = [7, 8, 9, 12] := by decide
theorem N_1_2_3_6 : search 11034 12 [1, 2, 3, 6] = false := by
  rw [search_step (target := 11034) (r := 11) (last := 6)
    (c := [1, 2, 3, 6]) (by decide) (by decide) (by decide), N_1_2_3_6_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3, 6] ++ [7] = [1, 2, 3, 6, 7] by rfl,
    show [1, 2, 3, 6] ++ [8] = [1, 2, 3, 6, 8] by rfl,
    show [1, 2, 3, 6] ++ [9] = [1, 2, 3, 6, 9] by rfl,
    show [1, 2, 3, 6] ++ [12] = [1, 2, 3, 6, 12] by rfl,
    N_1_2_3_6_7, N_1_2_3_6_8, N_1_2_3_6_9, N_1_2_3_6_12]
  rfl

private theorem N_1_2_3_candidates :
    candidates 11034 12 3 [1, 2, 3] = [4, 5, 6] := by decide
theorem N_1_2_3 : search 11034 13 [1, 2, 3] = false := by
  rw [search_step (target := 11034) (r := 12) (last := 3)
    (c := [1, 2, 3]) (by decide) (by decide) (by decide), N_1_2_3_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 3] ++ [4] = [1, 2, 3, 4] by rfl,
    show [1, 2, 3] ++ [5] = [1, 2, 3, 5] by rfl,
    show [1, 2, 3] ++ [6] = [1, 2, 3, 6] by rfl,
    N_1_2_3_4, N_1_2_3_5, N_1_2_3_6]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_6 : search 11034 11 [1, 2, 4, 5, 6] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_7 : search 11034 11 [1, 2, 4, 5, 7] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_8 : search 11034 11 [1, 2, 4, 5, 8] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_9 : search 11034 11 [1, 2, 4, 5, 9] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_10_11 : search 11034 10 [1, 2, 4, 5, 10, 11] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_10_12 : search 11034 10 [1, 2, 4, 5, 10, 12] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_10_14 : search 11034 10 [1, 2, 4, 5, 10, 14] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_10_15 : search 11034 10 [1, 2, 4, 5, 10, 15] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_10_20_22 : search 11034 9 [1, 2, 4, 5, 10, 20, 22] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_10_20_24 : search 11034 9 [1, 2, 4, 5, 10, 20, 24] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_10_20_25 : search 11034 9 [1, 2, 4, 5, 10, 20, 25] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_10_20_30 : search 11034 9 [1, 2, 4, 5, 10, 20, 30] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_10_20_40_44 : search 11034 8 [1, 2, 4, 5, 10, 20, 40, 44] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_10_20_40_45 : search 11034 8 [1, 2, 4, 5, 10, 20, 40, 45] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_10_20_40_50 : search 11034 8 [1, 2, 4, 5, 10, 20, 40, 50] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_10_20_40_60 : search 11034 8 [1, 2, 4, 5, 10, 20, 40, 60] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_5_10_20_40_80 : search 11034 8 [1, 2, 4, 5, 10, 20, 40, 80] = false := by decide +kernel

private theorem N_1_2_4_5_10_20_40_candidates :
    candidates 11034 8 40 [1, 2, 4, 5, 10, 20, 40] = [44, 45, 50, 60, 80] := by decide
theorem N_1_2_4_5_10_20_40 : search 11034 9 [1, 2, 4, 5, 10, 20, 40] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 40)
    (c := [1, 2, 4, 5, 10, 20, 40]) (by decide) (by decide) (by decide), N_1_2_4_5_10_20_40_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 5, 10, 20, 40] ++ [44] = [1, 2, 4, 5, 10, 20, 40, 44] by rfl,
    show [1, 2, 4, 5, 10, 20, 40] ++ [45] = [1, 2, 4, 5, 10, 20, 40, 45] by rfl,
    show [1, 2, 4, 5, 10, 20, 40] ++ [50] = [1, 2, 4, 5, 10, 20, 40, 50] by rfl,
    show [1, 2, 4, 5, 10, 20, 40] ++ [60] = [1, 2, 4, 5, 10, 20, 40, 60] by rfl,
    show [1, 2, 4, 5, 10, 20, 40] ++ [80] = [1, 2, 4, 5, 10, 20, 40, 80] by rfl,
    N_1_2_4_5_10_20_40_44, N_1_2_4_5_10_20_40_45, N_1_2_4_5_10_20_40_50, N_1_2_4_5_10_20_40_60, N_1_2_4_5_10_20_40_80]
  rfl

private theorem N_1_2_4_5_10_20_candidates :
    candidates 11034 9 20 [1, 2, 4, 5, 10, 20] = [22, 24, 25, 30, 40] := by decide
theorem N_1_2_4_5_10_20 : search 11034 10 [1, 2, 4, 5, 10, 20] = false := by
  rw [search_step (target := 11034) (r := 9) (last := 20)
    (c := [1, 2, 4, 5, 10, 20]) (by decide) (by decide) (by decide), N_1_2_4_5_10_20_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 5, 10, 20] ++ [22] = [1, 2, 4, 5, 10, 20, 22] by rfl,
    show [1, 2, 4, 5, 10, 20] ++ [24] = [1, 2, 4, 5, 10, 20, 24] by rfl,
    show [1, 2, 4, 5, 10, 20] ++ [25] = [1, 2, 4, 5, 10, 20, 25] by rfl,
    show [1, 2, 4, 5, 10, 20] ++ [30] = [1, 2, 4, 5, 10, 20, 30] by rfl,
    show [1, 2, 4, 5, 10, 20] ++ [40] = [1, 2, 4, 5, 10, 20, 40] by rfl,
    N_1_2_4_5_10_20_22, N_1_2_4_5_10_20_24, N_1_2_4_5_10_20_25, N_1_2_4_5_10_20_30, N_1_2_4_5_10_20_40]
  rfl

private theorem N_1_2_4_5_10_candidates :
    candidates 11034 10 10 [1, 2, 4, 5, 10] = [11, 12, 14, 15, 20] := by decide
theorem N_1_2_4_5_10 : search 11034 11 [1, 2, 4, 5, 10] = false := by
  rw [search_step (target := 11034) (r := 10) (last := 10)
    (c := [1, 2, 4, 5, 10]) (by decide) (by decide) (by decide), N_1_2_4_5_10_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 5, 10] ++ [11] = [1, 2, 4, 5, 10, 11] by rfl,
    show [1, 2, 4, 5, 10] ++ [12] = [1, 2, 4, 5, 10, 12] by rfl,
    show [1, 2, 4, 5, 10] ++ [14] = [1, 2, 4, 5, 10, 14] by rfl,
    show [1, 2, 4, 5, 10] ++ [15] = [1, 2, 4, 5, 10, 15] by rfl,
    show [1, 2, 4, 5, 10] ++ [20] = [1, 2, 4, 5, 10, 20] by rfl,
    N_1_2_4_5_10_11, N_1_2_4_5_10_12, N_1_2_4_5_10_14, N_1_2_4_5_10_15, N_1_2_4_5_10_20]
  rfl

private theorem N_1_2_4_5_candidates :
    candidates 11034 11 5 [1, 2, 4, 5] = [8, 6, 7, 9, 10] := by decide
theorem N_1_2_4_5 : search 11034 12 [1, 2, 4, 5] = false := by
  rw [search_step (target := 11034) (r := 11) (last := 5)
    (c := [1, 2, 4, 5]) (by decide) (by decide) (by decide), N_1_2_4_5_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 5] ++ [8] = [1, 2, 4, 5, 8] by rfl,
    show [1, 2, 4, 5] ++ [6] = [1, 2, 4, 5, 6] by rfl,
    show [1, 2, 4, 5] ++ [7] = [1, 2, 4, 5, 7] by rfl,
    show [1, 2, 4, 5] ++ [9] = [1, 2, 4, 5, 9] by rfl,
    show [1, 2, 4, 5] ++ [10] = [1, 2, 4, 5, 10] by rfl,
    N_1_2_4_5_8, N_1_2_4_5_6, N_1_2_4_5_7, N_1_2_4_5_9, N_1_2_4_5_10]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_7 : search 11034 11 [1, 2, 4, 6, 7] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_8 : search 11034 11 [1, 2, 4, 6, 8] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_10_11 : search 11034 10 [1, 2, 4, 6, 10, 11] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_10_12 : search 11034 10 [1, 2, 4, 6, 10, 12] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_10_14 : search 11034 10 [1, 2, 4, 6, 10, 14] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_10_16 : search 11034 10 [1, 2, 4, 6, 10, 16] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_10_20_22 : search 11034 9 [1, 2, 4, 6, 10, 20, 22] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_10_20_24 : search 11034 9 [1, 2, 4, 6, 10, 20, 24] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_10_20_26 : search 11034 9 [1, 2, 4, 6, 10, 20, 26] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_10_20_30 : search 11034 9 [1, 2, 4, 6, 10, 20, 30] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_10_20_40_44 : search 11034 8 [1, 2, 4, 6, 10, 20, 40, 44] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_10_20_40_46 : search 11034 8 [1, 2, 4, 6, 10, 20, 40, 46] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_10_20_40_50 : search 11034 8 [1, 2, 4, 6, 10, 20, 40, 50] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_10_20_40_60 : search 11034 8 [1, 2, 4, 6, 10, 20, 40, 60] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_10_20_40_80 : search 11034 8 [1, 2, 4, 6, 10, 20, 40, 80] = false := by decide +kernel

private theorem N_1_2_4_6_10_20_40_candidates :
    candidates 11034 8 40 [1, 2, 4, 6, 10, 20, 40] = [44, 46, 50, 60, 80] := by decide
theorem N_1_2_4_6_10_20_40 : search 11034 9 [1, 2, 4, 6, 10, 20, 40] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 40)
    (c := [1, 2, 4, 6, 10, 20, 40]) (by decide) (by decide) (by decide), N_1_2_4_6_10_20_40_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 6, 10, 20, 40] ++ [44] = [1, 2, 4, 6, 10, 20, 40, 44] by rfl,
    show [1, 2, 4, 6, 10, 20, 40] ++ [46] = [1, 2, 4, 6, 10, 20, 40, 46] by rfl,
    show [1, 2, 4, 6, 10, 20, 40] ++ [50] = [1, 2, 4, 6, 10, 20, 40, 50] by rfl,
    show [1, 2, 4, 6, 10, 20, 40] ++ [60] = [1, 2, 4, 6, 10, 20, 40, 60] by rfl,
    show [1, 2, 4, 6, 10, 20, 40] ++ [80] = [1, 2, 4, 6, 10, 20, 40, 80] by rfl,
    N_1_2_4_6_10_20_40_44, N_1_2_4_6_10_20_40_46, N_1_2_4_6_10_20_40_50, N_1_2_4_6_10_20_40_60, N_1_2_4_6_10_20_40_80]
  rfl

private theorem N_1_2_4_6_10_20_candidates :
    candidates 11034 9 20 [1, 2, 4, 6, 10, 20] = [22, 24, 26, 30, 40] := by decide
theorem N_1_2_4_6_10_20 : search 11034 10 [1, 2, 4, 6, 10, 20] = false := by
  rw [search_step (target := 11034) (r := 9) (last := 20)
    (c := [1, 2, 4, 6, 10, 20]) (by decide) (by decide) (by decide), N_1_2_4_6_10_20_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 6, 10, 20] ++ [22] = [1, 2, 4, 6, 10, 20, 22] by rfl,
    show [1, 2, 4, 6, 10, 20] ++ [24] = [1, 2, 4, 6, 10, 20, 24] by rfl,
    show [1, 2, 4, 6, 10, 20] ++ [26] = [1, 2, 4, 6, 10, 20, 26] by rfl,
    show [1, 2, 4, 6, 10, 20] ++ [30] = [1, 2, 4, 6, 10, 20, 30] by rfl,
    show [1, 2, 4, 6, 10, 20] ++ [40] = [1, 2, 4, 6, 10, 20, 40] by rfl,
    N_1_2_4_6_10_20_22, N_1_2_4_6_10_20_24, N_1_2_4_6_10_20_26, N_1_2_4_6_10_20_30, N_1_2_4_6_10_20_40]
  rfl

private theorem N_1_2_4_6_10_candidates :
    candidates 11034 10 10 [1, 2, 4, 6, 10] = [11, 12, 14, 16, 20] := by decide
theorem N_1_2_4_6_10 : search 11034 11 [1, 2, 4, 6, 10] = false := by
  rw [search_step (target := 11034) (r := 10) (last := 10)
    (c := [1, 2, 4, 6, 10]) (by decide) (by decide) (by decide), N_1_2_4_6_10_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 6, 10] ++ [11] = [1, 2, 4, 6, 10, 11] by rfl,
    show [1, 2, 4, 6, 10] ++ [12] = [1, 2, 4, 6, 10, 12] by rfl,
    show [1, 2, 4, 6, 10] ++ [14] = [1, 2, 4, 6, 10, 14] by rfl,
    show [1, 2, 4, 6, 10] ++ [16] = [1, 2, 4, 6, 10, 16] by rfl,
    show [1, 2, 4, 6, 10] ++ [20] = [1, 2, 4, 6, 10, 20] by rfl,
    N_1_2_4_6_10_11, N_1_2_4_6_10_12, N_1_2_4_6_10_14, N_1_2_4_6_10_16, N_1_2_4_6_10_20]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_13 : search 11034 10 [1, 2, 4, 6, 12, 13] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_14 : search 11034 10 [1, 2, 4, 6, 12, 14] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_16 : search 11034 10 [1, 2, 4, 6, 12, 16] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_18 : search 11034 10 [1, 2, 4, 6, 12, 18] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_25 : search 11034 9 [1, 2, 4, 6, 12, 24, 25] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_26 : search 11034 9 [1, 2, 4, 6, 12, 24, 26] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_28 : search 11034 9 [1, 2, 4, 6, 12, 24, 28] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_30 : search 11034 9 [1, 2, 4, 6, 12, 24, 30] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_36 : search 11034 9 [1, 2, 4, 6, 12, 24, 36] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_49 : search 11034 8 [1, 2, 4, 6, 12, 24, 48, 49] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_50 : search 11034 8 [1, 2, 4, 6, 12, 24, 48, 50] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_52 : search 11034 8 [1, 2, 4, 6, 12, 24, 48, 52] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_54 : search 11034 8 [1, 2, 4, 6, 12, 24, 48, 54] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_60 : search 11034 8 [1, 2, 4, 6, 12, 24, 48, 60] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_72 : search 11034 8 [1, 2, 4, 6, 12, 24, 48, 72] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_97 : search 11034 7 [1, 2, 4, 6, 12, 24, 48, 96, 97] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_98 : search 11034 7 [1, 2, 4, 6, 12, 24, 48, 96, 98] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_100 : search 11034 7 [1, 2, 4, 6, 12, 24, 48, 96, 100] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_102 : search 11034 7 [1, 2, 4, 6, 12, 24, 48, 96, 102] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_108 : search 11034 7 [1, 2, 4, 6, 12, 24, 48, 96, 108] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_120 : search 11034 7 [1, 2, 4, 6, 12, 24, 48, 96, 120] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_144 : search 11034 7 [1, 2, 4, 6, 12, 24, 48, 96, 144] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_193 : search 11034 6 [1, 2, 4, 6, 12, 24, 48, 96, 192, 193] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_194 : search 11034 6 [1, 2, 4, 6, 12, 24, 48, 96, 192, 194] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_196 : search 11034 6 [1, 2, 4, 6, 12, 24, 48, 96, 192, 196] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_198 : search 11034 6 [1, 2, 4, 6, 12, 24, 48, 96, 192, 198] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_204 : search 11034 6 [1, 2, 4, 6, 12, 24, 48, 96, 192, 204] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_216 : search 11034 6 [1, 2, 4, 6, 12, 24, 48, 96, 192, 216] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_240 : search 11034 6 [1, 2, 4, 6, 12, 24, 48, 96, 192, 240] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_288 : search 11034 6 [1, 2, 4, 6, 12, 24, 48, 96, 192, 288] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_385 : search 11034 5 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 385] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_386 : search 11034 5 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 386] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_388 : search 11034 5 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 388] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_390 : search 11034 5 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 390] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_396 : search 11034 5 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 396] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_408 : search 11034 5 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 408] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_432 : search 11034 5 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 432] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_480 : search 11034 5 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 480] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_576 : search 11034 5 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 576] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_769 : search 11034 4 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 769] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_770 : search 11034 4 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 770] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_772 : search 11034 4 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 772] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_774 : search 11034 4 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 774] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_780 : search 11034 4 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 780] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_792 : search 11034 4 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 792] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_816 : search 11034 4 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 816] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_864 : search 11034 4 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 864] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_960 : search 11034 4 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 960] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_1152 : search 11034 4 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1152] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_1536_1537 : search 11034 3 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1537] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_1536_1538 : search 11034 3 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1538] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_1536_1540 : search 11034 3 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1540] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_1536_1542 : search 11034 3 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1542] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_1536_1548 : search 11034 3 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1548] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_1536_1560 : search 11034 3 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1560] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_1536_1584 : search 11034 3 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1584] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_1536_1632 : search 11034 3 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1632] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_1536_1728 : search 11034 3 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1728] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_1536_1920 : search 11034 3 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1920] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_1536_2304 : search 11034 3 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 2304] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_6_12_24_48_96_192_384_768_1536_3072 : search 11034 3 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 3072] = false := by decide +kernel

private theorem N_1_2_4_6_12_24_48_96_192_384_768_1536_candidates :
    candidates 11034 3 1536 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] = [1537, 1538, 1540, 1542, 1548, 1560, 1584, 1632, 1728, 1920, 2304, 3072] := by decide
theorem N_1_2_4_6_12_24_48_96_192_384_768_1536 : search 11034 4 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] = false := by
  rw [search_step (target := 11034) (r := 3) (last := 1536)
    (c := [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536]) (by decide) (by decide) (by decide), N_1_2_4_6_12_24_48_96_192_384_768_1536_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1537] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1537] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1538] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1538] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1540] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1540] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1542] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1542] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1548] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1548] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1560] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1560] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1584] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1584] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1632] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1632] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1728] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1728] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1920] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 1920] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [2304] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 2304] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [3072] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 3072] by rfl,
    N_1_2_4_6_12_24_48_96_192_384_768_1536_1537, N_1_2_4_6_12_24_48_96_192_384_768_1536_1538, N_1_2_4_6_12_24_48_96_192_384_768_1536_1540, N_1_2_4_6_12_24_48_96_192_384_768_1536_1542, N_1_2_4_6_12_24_48_96_192_384_768_1536_1548, N_1_2_4_6_12_24_48_96_192_384_768_1536_1560, N_1_2_4_6_12_24_48_96_192_384_768_1536_1584, N_1_2_4_6_12_24_48_96_192_384_768_1536_1632, N_1_2_4_6_12_24_48_96_192_384_768_1536_1728, N_1_2_4_6_12_24_48_96_192_384_768_1536_1920, N_1_2_4_6_12_24_48_96_192_384_768_1536_2304, N_1_2_4_6_12_24_48_96_192_384_768_1536_3072]
  rfl

private theorem N_1_2_4_6_12_24_48_96_192_384_768_candidates :
    candidates 11034 4 768 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768] = [769, 770, 772, 774, 780, 792, 816, 864, 960, 1152, 1536] := by decide
theorem N_1_2_4_6_12_24_48_96_192_384_768 : search 11034 5 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768] = false := by
  rw [search_step (target := 11034) (r := 4) (last := 768)
    (c := [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768]) (by decide) (by decide) (by decide), N_1_2_4_6_12_24_48_96_192_384_768_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768] ++ [769] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 769] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768] ++ [770] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 770] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768] ++ [772] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 772] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768] ++ [774] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 774] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768] ++ [780] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 780] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768] ++ [792] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 792] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768] ++ [816] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 816] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768] ++ [864] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 864] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768] ++ [960] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 960] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768] ++ [1152] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1152] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768] ++ [1536] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768, 1536] by rfl,
    N_1_2_4_6_12_24_48_96_192_384_768_769, N_1_2_4_6_12_24_48_96_192_384_768_770, N_1_2_4_6_12_24_48_96_192_384_768_772, N_1_2_4_6_12_24_48_96_192_384_768_774, N_1_2_4_6_12_24_48_96_192_384_768_780, N_1_2_4_6_12_24_48_96_192_384_768_792, N_1_2_4_6_12_24_48_96_192_384_768_816, N_1_2_4_6_12_24_48_96_192_384_768_864, N_1_2_4_6_12_24_48_96_192_384_768_960, N_1_2_4_6_12_24_48_96_192_384_768_1152, N_1_2_4_6_12_24_48_96_192_384_768_1536]
  rfl

open ScholzTreeLower

private theorem N_1_2_4_6_12_24_48_96_192_384_candidates :
    candidates 11034 5 384 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384] = [385, 386, 388, 390, 396, 408, 432, 480, 576, 768] := by decide
theorem N_1_2_4_6_12_24_48_96_192_384 : search 11034 6 [1, 2, 4, 6, 12, 24, 48, 96, 192, 384] = false := by
  rw [search_step (target := 11034) (r := 5) (last := 384)
    (c := [1, 2, 4, 6, 12, 24, 48, 96, 192, 384]) (by decide) (by decide) (by decide), N_1_2_4_6_12_24_48_96_192_384_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384] ++ [385] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 385] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384] ++ [386] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 386] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384] ++ [388] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 388] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384] ++ [390] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 390] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384] ++ [396] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 396] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384] ++ [408] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 408] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384] ++ [432] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 432] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384] ++ [480] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 480] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384] ++ [576] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 576] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192, 384] ++ [768] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384, 768] by rfl,
    N_1_2_4_6_12_24_48_96_192_384_385, N_1_2_4_6_12_24_48_96_192_384_386, N_1_2_4_6_12_24_48_96_192_384_388, N_1_2_4_6_12_24_48_96_192_384_390, N_1_2_4_6_12_24_48_96_192_384_396, N_1_2_4_6_12_24_48_96_192_384_408, N_1_2_4_6_12_24_48_96_192_384_432, N_1_2_4_6_12_24_48_96_192_384_480, N_1_2_4_6_12_24_48_96_192_384_576, N_1_2_4_6_12_24_48_96_192_384_768]
  rfl

private theorem N_1_2_4_6_12_24_48_96_192_candidates :
    candidates 11034 6 192 [1, 2, 4, 6, 12, 24, 48, 96, 192] = [193, 194, 196, 198, 204, 216, 240, 288, 384] := by decide
theorem N_1_2_4_6_12_24_48_96_192 : search 11034 7 [1, 2, 4, 6, 12, 24, 48, 96, 192] = false := by
  rw [search_step (target := 11034) (r := 6) (last := 192)
    (c := [1, 2, 4, 6, 12, 24, 48, 96, 192]) (by decide) (by decide) (by decide), N_1_2_4_6_12_24_48_96_192_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 6, 12, 24, 48, 96, 192] ++ [193] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 193] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192] ++ [194] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 194] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192] ++ [196] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 196] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192] ++ [198] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 198] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192] ++ [204] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 204] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192] ++ [216] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 216] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192] ++ [240] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 240] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192] ++ [288] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 288] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96, 192] ++ [384] = [1, 2, 4, 6, 12, 24, 48, 96, 192, 384] by rfl,
    N_1_2_4_6_12_24_48_96_192_193, N_1_2_4_6_12_24_48_96_192_194, N_1_2_4_6_12_24_48_96_192_196, N_1_2_4_6_12_24_48_96_192_198, N_1_2_4_6_12_24_48_96_192_204, N_1_2_4_6_12_24_48_96_192_216, N_1_2_4_6_12_24_48_96_192_240, N_1_2_4_6_12_24_48_96_192_288, N_1_2_4_6_12_24_48_96_192_384]
  rfl

private theorem N_1_2_4_6_12_24_48_96_candidates :
    candidates 11034 7 96 [1, 2, 4, 6, 12, 24, 48, 96] = [97, 98, 100, 102, 108, 120, 144, 192] := by decide
theorem N_1_2_4_6_12_24_48_96 : search 11034 8 [1, 2, 4, 6, 12, 24, 48, 96] = false := by
  rw [search_step (target := 11034) (r := 7) (last := 96)
    (c := [1, 2, 4, 6, 12, 24, 48, 96]) (by decide) (by decide) (by decide), N_1_2_4_6_12_24_48_96_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 6, 12, 24, 48, 96] ++ [97] = [1, 2, 4, 6, 12, 24, 48, 96, 97] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96] ++ [98] = [1, 2, 4, 6, 12, 24, 48, 96, 98] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96] ++ [100] = [1, 2, 4, 6, 12, 24, 48, 96, 100] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96] ++ [102] = [1, 2, 4, 6, 12, 24, 48, 96, 102] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96] ++ [108] = [1, 2, 4, 6, 12, 24, 48, 96, 108] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96] ++ [120] = [1, 2, 4, 6, 12, 24, 48, 96, 120] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96] ++ [144] = [1, 2, 4, 6, 12, 24, 48, 96, 144] by rfl,
    show [1, 2, 4, 6, 12, 24, 48, 96] ++ [192] = [1, 2, 4, 6, 12, 24, 48, 96, 192] by rfl,
    N_1_2_4_6_12_24_48_96_97, N_1_2_4_6_12_24_48_96_98, N_1_2_4_6_12_24_48_96_100, N_1_2_4_6_12_24_48_96_102, N_1_2_4_6_12_24_48_96_108, N_1_2_4_6_12_24_48_96_120, N_1_2_4_6_12_24_48_96_144, N_1_2_4_6_12_24_48_96_192]
  rfl

private theorem N_1_2_4_6_12_24_48_candidates :
    candidates 11034 8 48 [1, 2, 4, 6, 12, 24, 48] = [49, 50, 52, 54, 60, 72, 96] := by decide
theorem N_1_2_4_6_12_24_48 : search 11034 9 [1, 2, 4, 6, 12, 24, 48] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 48)
    (c := [1, 2, 4, 6, 12, 24, 48]) (by decide) (by decide) (by decide), N_1_2_4_6_12_24_48_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 6, 12, 24, 48] ++ [49] = [1, 2, 4, 6, 12, 24, 48, 49] by rfl,
    show [1, 2, 4, 6, 12, 24, 48] ++ [50] = [1, 2, 4, 6, 12, 24, 48, 50] by rfl,
    show [1, 2, 4, 6, 12, 24, 48] ++ [52] = [1, 2, 4, 6, 12, 24, 48, 52] by rfl,
    show [1, 2, 4, 6, 12, 24, 48] ++ [54] = [1, 2, 4, 6, 12, 24, 48, 54] by rfl,
    show [1, 2, 4, 6, 12, 24, 48] ++ [60] = [1, 2, 4, 6, 12, 24, 48, 60] by rfl,
    show [1, 2, 4, 6, 12, 24, 48] ++ [72] = [1, 2, 4, 6, 12, 24, 48, 72] by rfl,
    show [1, 2, 4, 6, 12, 24, 48] ++ [96] = [1, 2, 4, 6, 12, 24, 48, 96] by rfl,
    N_1_2_4_6_12_24_48_49, N_1_2_4_6_12_24_48_50, N_1_2_4_6_12_24_48_52, N_1_2_4_6_12_24_48_54, N_1_2_4_6_12_24_48_60, N_1_2_4_6_12_24_48_72, N_1_2_4_6_12_24_48_96]
  rfl

private theorem N_1_2_4_6_12_24_candidates :
    candidates 11034 9 24 [1, 2, 4, 6, 12, 24] = [25, 26, 28, 30, 36, 48] := by decide
theorem N_1_2_4_6_12_24 : search 11034 10 [1, 2, 4, 6, 12, 24] = false := by
  rw [search_step (target := 11034) (r := 9) (last := 24)
    (c := [1, 2, 4, 6, 12, 24]) (by decide) (by decide) (by decide), N_1_2_4_6_12_24_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 6, 12, 24] ++ [25] = [1, 2, 4, 6, 12, 24, 25] by rfl,
    show [1, 2, 4, 6, 12, 24] ++ [26] = [1, 2, 4, 6, 12, 24, 26] by rfl,
    show [1, 2, 4, 6, 12, 24] ++ [28] = [1, 2, 4, 6, 12, 24, 28] by rfl,
    show [1, 2, 4, 6, 12, 24] ++ [30] = [1, 2, 4, 6, 12, 24, 30] by rfl,
    show [1, 2, 4, 6, 12, 24] ++ [36] = [1, 2, 4, 6, 12, 24, 36] by rfl,
    show [1, 2, 4, 6, 12, 24] ++ [48] = [1, 2, 4, 6, 12, 24, 48] by rfl,
    N_1_2_4_6_12_24_25, N_1_2_4_6_12_24_26, N_1_2_4_6_12_24_28, N_1_2_4_6_12_24_30, N_1_2_4_6_12_24_36, N_1_2_4_6_12_24_48]
  rfl

private theorem N_1_2_4_6_12_candidates :
    candidates 11034 10 12 [1, 2, 4, 6, 12] = [13, 14, 16, 18, 24] := by decide
theorem N_1_2_4_6_12 : search 11034 11 [1, 2, 4, 6, 12] = false := by
  rw [search_step (target := 11034) (r := 10) (last := 12)
    (c := [1, 2, 4, 6, 12]) (by decide) (by decide) (by decide), N_1_2_4_6_12_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 6, 12] ++ [13] = [1, 2, 4, 6, 12, 13] by rfl,
    show [1, 2, 4, 6, 12] ++ [14] = [1, 2, 4, 6, 12, 14] by rfl,
    show [1, 2, 4, 6, 12] ++ [16] = [1, 2, 4, 6, 12, 16] by rfl,
    show [1, 2, 4, 6, 12] ++ [18] = [1, 2, 4, 6, 12, 18] by rfl,
    show [1, 2, 4, 6, 12] ++ [24] = [1, 2, 4, 6, 12, 24] by rfl,
    N_1_2_4_6_12_13, N_1_2_4_6_12_14, N_1_2_4_6_12_16, N_1_2_4_6_12_18, N_1_2_4_6_12_24]
  rfl

private theorem N_1_2_4_6_candidates :
    candidates 11034 11 6 [1, 2, 4, 6] = [7, 8, 10, 12] := by decide
theorem N_1_2_4_6 : search 11034 12 [1, 2, 4, 6] = false := by
  rw [search_step (target := 11034) (r := 11) (last := 6)
    (c := [1, 2, 4, 6]) (by decide) (by decide) (by decide), N_1_2_4_6_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 6] ++ [7] = [1, 2, 4, 6, 7] by rfl,
    show [1, 2, 4, 6] ++ [8] = [1, 2, 4, 6, 8] by rfl,
    show [1, 2, 4, 6] ++ [10] = [1, 2, 4, 6, 10] by rfl,
    show [1, 2, 4, 6] ++ [12] = [1, 2, 4, 6, 12] by rfl,
    N_1_2_4_6_7, N_1_2_4_6_8, N_1_2_4_6_10, N_1_2_4_6_12]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_9_11 : search 11034 10 [1, 2, 4, 8, 9, 11] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_9_12 : search 11034 10 [1, 2, 4, 8, 9, 12] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_9_13 : search 11034 10 [1, 2, 4, 8, 9, 13] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_9_16 : search 11034 10 [1, 2, 4, 8, 9, 16] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_9_17 : search 11034 10 [1, 2, 4, 8, 9, 17] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_9_18 : search 11034 10 [1, 2, 4, 8, 9, 18] = false := by decide +kernel

private theorem N_1_2_4_8_9_candidates :
    candidates 11034 10 9 [1, 2, 4, 8, 9] = [12, 16, 11, 13, 17, 18] := by decide
theorem N_1_2_4_8_9 : search 11034 11 [1, 2, 4, 8, 9] = false := by
  rw [search_step (target := 11034) (r := 10) (last := 9)
    (c := [1, 2, 4, 8, 9]) (by decide) (by decide) (by decide), N_1_2_4_8_9_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 9] ++ [12] = [1, 2, 4, 8, 9, 12] by rfl,
    show [1, 2, 4, 8, 9] ++ [16] = [1, 2, 4, 8, 9, 16] by rfl,
    show [1, 2, 4, 8, 9] ++ [11] = [1, 2, 4, 8, 9, 11] by rfl,
    show [1, 2, 4, 8, 9] ++ [13] = [1, 2, 4, 8, 9, 13] by rfl,
    show [1, 2, 4, 8, 9] ++ [17] = [1, 2, 4, 8, 9, 17] by rfl,
    show [1, 2, 4, 8, 9] ++ [18] = [1, 2, 4, 8, 9, 18] by rfl,
    N_1_2_4_8_9_12, N_1_2_4_8_9_16, N_1_2_4_8_9_11, N_1_2_4_8_9_13, N_1_2_4_8_9_17, N_1_2_4_8_9_18]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_10_11 : search 11034 10 [1, 2, 4, 8, 10, 11] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_10_12 : search 11034 10 [1, 2, 4, 8, 10, 12] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_10_14 : search 11034 10 [1, 2, 4, 8, 10, 14] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_10_16 : search 11034 10 [1, 2, 4, 8, 10, 16] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_10_18 : search 11034 10 [1, 2, 4, 8, 10, 18] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_10_20_22 : search 11034 9 [1, 2, 4, 8, 10, 20, 22] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_10_20_24 : search 11034 9 [1, 2, 4, 8, 10, 20, 24] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_10_20_28 : search 11034 9 [1, 2, 4, 8, 10, 20, 28] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_10_20_30 : search 11034 9 [1, 2, 4, 8, 10, 20, 30] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_10_20_40_44 : search 11034 8 [1, 2, 4, 8, 10, 20, 40, 44] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_10_20_40_48 : search 11034 8 [1, 2, 4, 8, 10, 20, 40, 48] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_10_20_40_50 : search 11034 8 [1, 2, 4, 8, 10, 20, 40, 50] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_10_20_40_60 : search 11034 8 [1, 2, 4, 8, 10, 20, 40, 60] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_10_20_40_80 : search 11034 8 [1, 2, 4, 8, 10, 20, 40, 80] = false := by decide +kernel

private theorem N_1_2_4_8_10_20_40_candidates :
    candidates 11034 8 40 [1, 2, 4, 8, 10, 20, 40] = [44, 48, 50, 60, 80] := by decide
theorem N_1_2_4_8_10_20_40 : search 11034 9 [1, 2, 4, 8, 10, 20, 40] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 40)
    (c := [1, 2, 4, 8, 10, 20, 40]) (by decide) (by decide) (by decide), N_1_2_4_8_10_20_40_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 10, 20, 40] ++ [44] = [1, 2, 4, 8, 10, 20, 40, 44] by rfl,
    show [1, 2, 4, 8, 10, 20, 40] ++ [48] = [1, 2, 4, 8, 10, 20, 40, 48] by rfl,
    show [1, 2, 4, 8, 10, 20, 40] ++ [50] = [1, 2, 4, 8, 10, 20, 40, 50] by rfl,
    show [1, 2, 4, 8, 10, 20, 40] ++ [60] = [1, 2, 4, 8, 10, 20, 40, 60] by rfl,
    show [1, 2, 4, 8, 10, 20, 40] ++ [80] = [1, 2, 4, 8, 10, 20, 40, 80] by rfl,
    N_1_2_4_8_10_20_40_44, N_1_2_4_8_10_20_40_48, N_1_2_4_8_10_20_40_50, N_1_2_4_8_10_20_40_60, N_1_2_4_8_10_20_40_80]
  rfl

private theorem N_1_2_4_8_10_20_candidates :
    candidates 11034 9 20 [1, 2, 4, 8, 10, 20] = [22, 24, 28, 30, 40] := by decide
theorem N_1_2_4_8_10_20 : search 11034 10 [1, 2, 4, 8, 10, 20] = false := by
  rw [search_step (target := 11034) (r := 9) (last := 20)
    (c := [1, 2, 4, 8, 10, 20]) (by decide) (by decide) (by decide), N_1_2_4_8_10_20_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 10, 20] ++ [22] = [1, 2, 4, 8, 10, 20, 22] by rfl,
    show [1, 2, 4, 8, 10, 20] ++ [24] = [1, 2, 4, 8, 10, 20, 24] by rfl,
    show [1, 2, 4, 8, 10, 20] ++ [28] = [1, 2, 4, 8, 10, 20, 28] by rfl,
    show [1, 2, 4, 8, 10, 20] ++ [30] = [1, 2, 4, 8, 10, 20, 30] by rfl,
    show [1, 2, 4, 8, 10, 20] ++ [40] = [1, 2, 4, 8, 10, 20, 40] by rfl,
    N_1_2_4_8_10_20_22, N_1_2_4_8_10_20_24, N_1_2_4_8_10_20_28, N_1_2_4_8_10_20_30, N_1_2_4_8_10_20_40]
  rfl

private theorem N_1_2_4_8_10_candidates :
    candidates 11034 10 10 [1, 2, 4, 8, 10] = [16, 11, 12, 14, 18, 20] := by decide
theorem N_1_2_4_8_10 : search 11034 11 [1, 2, 4, 8, 10] = false := by
  rw [search_step (target := 11034) (r := 10) (last := 10)
    (c := [1, 2, 4, 8, 10]) (by decide) (by decide) (by decide), N_1_2_4_8_10_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 10] ++ [16] = [1, 2, 4, 8, 10, 16] by rfl,
    show [1, 2, 4, 8, 10] ++ [11] = [1, 2, 4, 8, 10, 11] by rfl,
    show [1, 2, 4, 8, 10] ++ [12] = [1, 2, 4, 8, 10, 12] by rfl,
    show [1, 2, 4, 8, 10] ++ [14] = [1, 2, 4, 8, 10, 14] by rfl,
    show [1, 2, 4, 8, 10] ++ [18] = [1, 2, 4, 8, 10, 18] by rfl,
    show [1, 2, 4, 8, 10] ++ [20] = [1, 2, 4, 8, 10, 20] by rfl,
    N_1_2_4_8_10_16, N_1_2_4_8_10_11, N_1_2_4_8_10_12, N_1_2_4_8_10_14, N_1_2_4_8_10_18, N_1_2_4_8_10_20]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_13 : search 11034 10 [1, 2, 4, 8, 12, 13] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_14 : search 11034 10 [1, 2, 4, 8, 12, 14] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_16 : search 11034 10 [1, 2, 4, 8, 12, 16] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_20_22 : search 11034 9 [1, 2, 4, 8, 12, 20, 22] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_20_24 : search 11034 9 [1, 2, 4, 8, 12, 20, 24] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_20_28 : search 11034 9 [1, 2, 4, 8, 12, 20, 28] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_20_32 : search 11034 9 [1, 2, 4, 8, 12, 20, 32] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_20_40_44 : search 11034 8 [1, 2, 4, 8, 12, 20, 40, 44] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_20_40_48 : search 11034 8 [1, 2, 4, 8, 12, 20, 40, 48] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_20_40_52 : search 11034 8 [1, 2, 4, 8, 12, 20, 40, 52] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_20_40_60 : search 11034 8 [1, 2, 4, 8, 12, 20, 40, 60] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_20_40_80 : search 11034 8 [1, 2, 4, 8, 12, 20, 40, 80] = false := by decide +kernel

private theorem N_1_2_4_8_12_20_40_candidates :
    candidates 11034 8 40 [1, 2, 4, 8, 12, 20, 40] = [44, 48, 52, 60, 80] := by decide
theorem N_1_2_4_8_12_20_40 : search 11034 9 [1, 2, 4, 8, 12, 20, 40] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 40)
    (c := [1, 2, 4, 8, 12, 20, 40]) (by decide) (by decide) (by decide), N_1_2_4_8_12_20_40_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 12, 20, 40] ++ [44] = [1, 2, 4, 8, 12, 20, 40, 44] by rfl,
    show [1, 2, 4, 8, 12, 20, 40] ++ [48] = [1, 2, 4, 8, 12, 20, 40, 48] by rfl,
    show [1, 2, 4, 8, 12, 20, 40] ++ [52] = [1, 2, 4, 8, 12, 20, 40, 52] by rfl,
    show [1, 2, 4, 8, 12, 20, 40] ++ [60] = [1, 2, 4, 8, 12, 20, 40, 60] by rfl,
    show [1, 2, 4, 8, 12, 20, 40] ++ [80] = [1, 2, 4, 8, 12, 20, 40, 80] by rfl,
    N_1_2_4_8_12_20_40_44, N_1_2_4_8_12_20_40_48, N_1_2_4_8_12_20_40_52, N_1_2_4_8_12_20_40_60, N_1_2_4_8_12_20_40_80]
  rfl

private theorem N_1_2_4_8_12_20_candidates :
    candidates 11034 9 20 [1, 2, 4, 8, 12, 20] = [22, 24, 28, 32, 40] := by decide
theorem N_1_2_4_8_12_20 : search 11034 10 [1, 2, 4, 8, 12, 20] = false := by
  rw [search_step (target := 11034) (r := 9) (last := 20)
    (c := [1, 2, 4, 8, 12, 20]) (by decide) (by decide) (by decide), N_1_2_4_8_12_20_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 12, 20] ++ [22] = [1, 2, 4, 8, 12, 20, 22] by rfl,
    show [1, 2, 4, 8, 12, 20] ++ [24] = [1, 2, 4, 8, 12, 20, 24] by rfl,
    show [1, 2, 4, 8, 12, 20] ++ [28] = [1, 2, 4, 8, 12, 20, 28] by rfl,
    show [1, 2, 4, 8, 12, 20] ++ [32] = [1, 2, 4, 8, 12, 20, 32] by rfl,
    show [1, 2, 4, 8, 12, 20] ++ [40] = [1, 2, 4, 8, 12, 20, 40] by rfl,
    N_1_2_4_8_12_20_22, N_1_2_4_8_12_20_24, N_1_2_4_8_12_20_28, N_1_2_4_8_12_20_32, N_1_2_4_8_12_20_40]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_25 : search 11034 9 [1, 2, 4, 8, 12, 24, 25] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_26 : search 11034 9 [1, 2, 4, 8, 12, 24, 26] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_28 : search 11034 9 [1, 2, 4, 8, 12, 24, 28] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_32 : search 11034 9 [1, 2, 4, 8, 12, 24, 32] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_36 : search 11034 9 [1, 2, 4, 8, 12, 24, 36] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_49 : search 11034 8 [1, 2, 4, 8, 12, 24, 48, 49] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_50 : search 11034 8 [1, 2, 4, 8, 12, 24, 48, 50] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_52 : search 11034 8 [1, 2, 4, 8, 12, 24, 48, 52] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_56 : search 11034 8 [1, 2, 4, 8, 12, 24, 48, 56] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_60 : search 11034 8 [1, 2, 4, 8, 12, 24, 48, 60] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_72 : search 11034 8 [1, 2, 4, 8, 12, 24, 48, 72] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_97 : search 11034 7 [1, 2, 4, 8, 12, 24, 48, 96, 97] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_98 : search 11034 7 [1, 2, 4, 8, 12, 24, 48, 96, 98] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_100 : search 11034 7 [1, 2, 4, 8, 12, 24, 48, 96, 100] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_104 : search 11034 7 [1, 2, 4, 8, 12, 24, 48, 96, 104] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_108 : search 11034 7 [1, 2, 4, 8, 12, 24, 48, 96, 108] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_120 : search 11034 7 [1, 2, 4, 8, 12, 24, 48, 96, 120] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_144 : search 11034 7 [1, 2, 4, 8, 12, 24, 48, 96, 144] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_193 : search 11034 6 [1, 2, 4, 8, 12, 24, 48, 96, 192, 193] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_194 : search 11034 6 [1, 2, 4, 8, 12, 24, 48, 96, 192, 194] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_196 : search 11034 6 [1, 2, 4, 8, 12, 24, 48, 96, 192, 196] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_200 : search 11034 6 [1, 2, 4, 8, 12, 24, 48, 96, 192, 200] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_204 : search 11034 6 [1, 2, 4, 8, 12, 24, 48, 96, 192, 204] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_216 : search 11034 6 [1, 2, 4, 8, 12, 24, 48, 96, 192, 216] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_240 : search 11034 6 [1, 2, 4, 8, 12, 24, 48, 96, 192, 240] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_288 : search 11034 6 [1, 2, 4, 8, 12, 24, 48, 96, 192, 288] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_385 : search 11034 5 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 385] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_386 : search 11034 5 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 386] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_388 : search 11034 5 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 388] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_392 : search 11034 5 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 392] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_396 : search 11034 5 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 396] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_408 : search 11034 5 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 408] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_432 : search 11034 5 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 432] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_480 : search 11034 5 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 480] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_576 : search 11034 5 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 576] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_769 : search 11034 4 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 769] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_770 : search 11034 4 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 770] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_772 : search 11034 4 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 772] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_776 : search 11034 4 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 776] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_780 : search 11034 4 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 780] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_792 : search 11034 4 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 792] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_816 : search 11034 4 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 816] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_864 : search 11034 4 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 864] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_960 : search 11034 4 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 960] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_1152 : search 11034 4 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1152] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_1536_1537 : search 11034 3 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1537] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_1536_1538 : search 11034 3 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1538] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_1536_1540 : search 11034 3 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1540] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_1536_1544 : search 11034 3 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1544] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_1536_1548 : search 11034 3 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1548] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_1536_1560 : search 11034 3 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1560] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_1536_1584 : search 11034 3 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1584] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_1536_1632 : search 11034 3 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1632] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_1536_1728 : search 11034 3 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1728] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_1536_1920 : search 11034 3 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1920] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_1536_2304 : search 11034 3 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 2304] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_12_24_48_96_192_384_768_1536_3072 : search 11034 3 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 3072] = false := by decide +kernel

private theorem N_1_2_4_8_12_24_48_96_192_384_768_1536_candidates :
    candidates 11034 3 1536 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] = [1537, 1538, 1540, 1544, 1548, 1560, 1584, 1632, 1728, 1920, 2304, 3072] := by decide
theorem N_1_2_4_8_12_24_48_96_192_384_768_1536 : search 11034 4 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] = false := by
  rw [search_step (target := 11034) (r := 3) (last := 1536)
    (c := [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536]) (by decide) (by decide) (by decide), N_1_2_4_8_12_24_48_96_192_384_768_1536_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1537] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1537] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1538] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1538] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1540] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1540] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1544] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1544] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1548] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1548] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1560] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1560] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1584] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1584] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1632] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1632] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1728] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1728] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [1920] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 1920] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [2304] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 2304] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] ++ [3072] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536, 3072] by rfl,
    N_1_2_4_8_12_24_48_96_192_384_768_1536_1537, N_1_2_4_8_12_24_48_96_192_384_768_1536_1538, N_1_2_4_8_12_24_48_96_192_384_768_1536_1540, N_1_2_4_8_12_24_48_96_192_384_768_1536_1544, N_1_2_4_8_12_24_48_96_192_384_768_1536_1548, N_1_2_4_8_12_24_48_96_192_384_768_1536_1560, N_1_2_4_8_12_24_48_96_192_384_768_1536_1584, N_1_2_4_8_12_24_48_96_192_384_768_1536_1632, N_1_2_4_8_12_24_48_96_192_384_768_1536_1728, N_1_2_4_8_12_24_48_96_192_384_768_1536_1920, N_1_2_4_8_12_24_48_96_192_384_768_1536_2304, N_1_2_4_8_12_24_48_96_192_384_768_1536_3072]
  rfl

private theorem N_1_2_4_8_12_24_48_96_192_384_768_candidates :
    candidates 11034 4 768 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768] = [769, 770, 772, 776, 780, 792, 816, 864, 960, 1152, 1536] := by decide
theorem N_1_2_4_8_12_24_48_96_192_384_768 : search 11034 5 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768] = false := by
  rw [search_step (target := 11034) (r := 4) (last := 768)
    (c := [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768]) (by decide) (by decide) (by decide), N_1_2_4_8_12_24_48_96_192_384_768_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768] ++ [769] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 769] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768] ++ [770] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 770] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768] ++ [772] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 772] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768] ++ [776] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 776] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768] ++ [780] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 780] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768] ++ [792] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 792] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768] ++ [816] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 816] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768] ++ [864] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 864] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768] ++ [960] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 960] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768] ++ [1152] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1152] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768] ++ [1536] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768, 1536] by rfl,
    N_1_2_4_8_12_24_48_96_192_384_768_769, N_1_2_4_8_12_24_48_96_192_384_768_770, N_1_2_4_8_12_24_48_96_192_384_768_772, N_1_2_4_8_12_24_48_96_192_384_768_776, N_1_2_4_8_12_24_48_96_192_384_768_780, N_1_2_4_8_12_24_48_96_192_384_768_792, N_1_2_4_8_12_24_48_96_192_384_768_816, N_1_2_4_8_12_24_48_96_192_384_768_864, N_1_2_4_8_12_24_48_96_192_384_768_960, N_1_2_4_8_12_24_48_96_192_384_768_1152, N_1_2_4_8_12_24_48_96_192_384_768_1536]
  rfl

private theorem N_1_2_4_8_12_24_48_96_192_384_candidates :
    candidates 11034 5 384 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384] = [385, 386, 388, 392, 396, 408, 432, 480, 576, 768] := by decide
theorem N_1_2_4_8_12_24_48_96_192_384 : search 11034 6 [1, 2, 4, 8, 12, 24, 48, 96, 192, 384] = false := by
  rw [search_step (target := 11034) (r := 5) (last := 384)
    (c := [1, 2, 4, 8, 12, 24, 48, 96, 192, 384]) (by decide) (by decide) (by decide), N_1_2_4_8_12_24_48_96_192_384_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384] ++ [385] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 385] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384] ++ [386] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 386] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384] ++ [388] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 388] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384] ++ [392] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 392] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384] ++ [396] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 396] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384] ++ [408] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 408] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384] ++ [432] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 432] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384] ++ [480] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 480] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384] ++ [576] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 576] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192, 384] ++ [768] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384, 768] by rfl,
    N_1_2_4_8_12_24_48_96_192_384_385, N_1_2_4_8_12_24_48_96_192_384_386, N_1_2_4_8_12_24_48_96_192_384_388, N_1_2_4_8_12_24_48_96_192_384_392, N_1_2_4_8_12_24_48_96_192_384_396, N_1_2_4_8_12_24_48_96_192_384_408, N_1_2_4_8_12_24_48_96_192_384_432, N_1_2_4_8_12_24_48_96_192_384_480, N_1_2_4_8_12_24_48_96_192_384_576, N_1_2_4_8_12_24_48_96_192_384_768]
  rfl

private theorem N_1_2_4_8_12_24_48_96_192_candidates :
    candidates 11034 6 192 [1, 2, 4, 8, 12, 24, 48, 96, 192] = [193, 194, 196, 200, 204, 216, 240, 288, 384] := by decide
theorem N_1_2_4_8_12_24_48_96_192 : search 11034 7 [1, 2, 4, 8, 12, 24, 48, 96, 192] = false := by
  rw [search_step (target := 11034) (r := 6) (last := 192)
    (c := [1, 2, 4, 8, 12, 24, 48, 96, 192]) (by decide) (by decide) (by decide), N_1_2_4_8_12_24_48_96_192_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 12, 24, 48, 96, 192] ++ [193] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 193] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192] ++ [194] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 194] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192] ++ [196] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 196] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192] ++ [200] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 200] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192] ++ [204] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 204] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192] ++ [216] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 216] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192] ++ [240] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 240] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192] ++ [288] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 288] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96, 192] ++ [384] = [1, 2, 4, 8, 12, 24, 48, 96, 192, 384] by rfl,
    N_1_2_4_8_12_24_48_96_192_193, N_1_2_4_8_12_24_48_96_192_194, N_1_2_4_8_12_24_48_96_192_196, N_1_2_4_8_12_24_48_96_192_200, N_1_2_4_8_12_24_48_96_192_204, N_1_2_4_8_12_24_48_96_192_216, N_1_2_4_8_12_24_48_96_192_240, N_1_2_4_8_12_24_48_96_192_288, N_1_2_4_8_12_24_48_96_192_384]
  rfl

private theorem N_1_2_4_8_12_24_48_96_candidates :
    candidates 11034 7 96 [1, 2, 4, 8, 12, 24, 48, 96] = [97, 98, 100, 104, 108, 120, 144, 192] := by decide
theorem N_1_2_4_8_12_24_48_96 : search 11034 8 [1, 2, 4, 8, 12, 24, 48, 96] = false := by
  rw [search_step (target := 11034) (r := 7) (last := 96)
    (c := [1, 2, 4, 8, 12, 24, 48, 96]) (by decide) (by decide) (by decide), N_1_2_4_8_12_24_48_96_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 12, 24, 48, 96] ++ [97] = [1, 2, 4, 8, 12, 24, 48, 96, 97] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96] ++ [98] = [1, 2, 4, 8, 12, 24, 48, 96, 98] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96] ++ [100] = [1, 2, 4, 8, 12, 24, 48, 96, 100] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96] ++ [104] = [1, 2, 4, 8, 12, 24, 48, 96, 104] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96] ++ [108] = [1, 2, 4, 8, 12, 24, 48, 96, 108] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96] ++ [120] = [1, 2, 4, 8, 12, 24, 48, 96, 120] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96] ++ [144] = [1, 2, 4, 8, 12, 24, 48, 96, 144] by rfl,
    show [1, 2, 4, 8, 12, 24, 48, 96] ++ [192] = [1, 2, 4, 8, 12, 24, 48, 96, 192] by rfl,
    N_1_2_4_8_12_24_48_96_97, N_1_2_4_8_12_24_48_96_98, N_1_2_4_8_12_24_48_96_100, N_1_2_4_8_12_24_48_96_104, N_1_2_4_8_12_24_48_96_108, N_1_2_4_8_12_24_48_96_120, N_1_2_4_8_12_24_48_96_144, N_1_2_4_8_12_24_48_96_192]
  rfl

private theorem N_1_2_4_8_12_24_48_candidates :
    candidates 11034 8 48 [1, 2, 4, 8, 12, 24, 48] = [49, 50, 52, 56, 60, 72, 96] := by decide
theorem N_1_2_4_8_12_24_48 : search 11034 9 [1, 2, 4, 8, 12, 24, 48] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 48)
    (c := [1, 2, 4, 8, 12, 24, 48]) (by decide) (by decide) (by decide), N_1_2_4_8_12_24_48_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 12, 24, 48] ++ [49] = [1, 2, 4, 8, 12, 24, 48, 49] by rfl,
    show [1, 2, 4, 8, 12, 24, 48] ++ [50] = [1, 2, 4, 8, 12, 24, 48, 50] by rfl,
    show [1, 2, 4, 8, 12, 24, 48] ++ [52] = [1, 2, 4, 8, 12, 24, 48, 52] by rfl,
    show [1, 2, 4, 8, 12, 24, 48] ++ [56] = [1, 2, 4, 8, 12, 24, 48, 56] by rfl,
    show [1, 2, 4, 8, 12, 24, 48] ++ [60] = [1, 2, 4, 8, 12, 24, 48, 60] by rfl,
    show [1, 2, 4, 8, 12, 24, 48] ++ [72] = [1, 2, 4, 8, 12, 24, 48, 72] by rfl,
    show [1, 2, 4, 8, 12, 24, 48] ++ [96] = [1, 2, 4, 8, 12, 24, 48, 96] by rfl,
    N_1_2_4_8_12_24_48_49, N_1_2_4_8_12_24_48_50, N_1_2_4_8_12_24_48_52, N_1_2_4_8_12_24_48_56, N_1_2_4_8_12_24_48_60, N_1_2_4_8_12_24_48_72, N_1_2_4_8_12_24_48_96]
  rfl

private theorem N_1_2_4_8_12_24_candidates :
    candidates 11034 9 24 [1, 2, 4, 8, 12, 24] = [25, 26, 28, 32, 36, 48] := by decide
theorem N_1_2_4_8_12_24 : search 11034 10 [1, 2, 4, 8, 12, 24] = false := by
  rw [search_step (target := 11034) (r := 9) (last := 24)
    (c := [1, 2, 4, 8, 12, 24]) (by decide) (by decide) (by decide), N_1_2_4_8_12_24_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 12, 24] ++ [25] = [1, 2, 4, 8, 12, 24, 25] by rfl,
    show [1, 2, 4, 8, 12, 24] ++ [26] = [1, 2, 4, 8, 12, 24, 26] by rfl,
    show [1, 2, 4, 8, 12, 24] ++ [28] = [1, 2, 4, 8, 12, 24, 28] by rfl,
    show [1, 2, 4, 8, 12, 24] ++ [32] = [1, 2, 4, 8, 12, 24, 32] by rfl,
    show [1, 2, 4, 8, 12, 24] ++ [36] = [1, 2, 4, 8, 12, 24, 36] by rfl,
    show [1, 2, 4, 8, 12, 24] ++ [48] = [1, 2, 4, 8, 12, 24, 48] by rfl,
    N_1_2_4_8_12_24_25, N_1_2_4_8_12_24_26, N_1_2_4_8_12_24_28, N_1_2_4_8_12_24_32, N_1_2_4_8_12_24_36, N_1_2_4_8_12_24_48]
  rfl

private theorem N_1_2_4_8_12_candidates :
    candidates 11034 10 12 [1, 2, 4, 8, 12] = [13, 14, 16, 20, 24] := by decide
theorem N_1_2_4_8_12 : search 11034 11 [1, 2, 4, 8, 12] = false := by
  rw [search_step (target := 11034) (r := 10) (last := 12)
    (c := [1, 2, 4, 8, 12]) (by decide) (by decide) (by decide), N_1_2_4_8_12_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 12] ++ [13] = [1, 2, 4, 8, 12, 13] by rfl,
    show [1, 2, 4, 8, 12] ++ [14] = [1, 2, 4, 8, 12, 14] by rfl,
    show [1, 2, 4, 8, 12] ++ [16] = [1, 2, 4, 8, 12, 16] by rfl,
    show [1, 2, 4, 8, 12] ++ [20] = [1, 2, 4, 8, 12, 20] by rfl,
    show [1, 2, 4, 8, 12] ++ [24] = [1, 2, 4, 8, 12, 24] by rfl,
    N_1_2_4_8_12_13, N_1_2_4_8_12_14, N_1_2_4_8_12_16, N_1_2_4_8_12_20, N_1_2_4_8_12_24]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_17 : search 11034 10 [1, 2, 4, 8, 16, 17] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_18_22 : search 11034 9 [1, 2, 4, 8, 16, 18, 22] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_18_24 : search 11034 9 [1, 2, 4, 8, 16, 18, 24] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_18_26 : search 11034 9 [1, 2, 4, 8, 16, 18, 26] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_18_32 : search 11034 9 [1, 2, 4, 8, 16, 18, 32] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_18_34 : search 11034 9 [1, 2, 4, 8, 16, 18, 34] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_18_36 : search 11034 9 [1, 2, 4, 8, 16, 18, 36] = false := by decide +kernel

private theorem N_1_2_4_8_16_18_candidates :
    candidates 11034 9 18 [1, 2, 4, 8, 16, 18] = [24, 32, 22, 26, 34, 36] := by decide
theorem N_1_2_4_8_16_18 : search 11034 10 [1, 2, 4, 8, 16, 18] = false := by
  rw [search_step (target := 11034) (r := 9) (last := 18)
    (c := [1, 2, 4, 8, 16, 18]) (by decide) (by decide) (by decide), N_1_2_4_8_16_18_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 18] ++ [24] = [1, 2, 4, 8, 16, 18, 24] by rfl,
    show [1, 2, 4, 8, 16, 18] ++ [32] = [1, 2, 4, 8, 16, 18, 32] by rfl,
    show [1, 2, 4, 8, 16, 18] ++ [22] = [1, 2, 4, 8, 16, 18, 22] by rfl,
    show [1, 2, 4, 8, 16, 18] ++ [26] = [1, 2, 4, 8, 16, 18, 26] by rfl,
    show [1, 2, 4, 8, 16, 18] ++ [34] = [1, 2, 4, 8, 16, 18, 34] by rfl,
    show [1, 2, 4, 8, 16, 18] ++ [36] = [1, 2, 4, 8, 16, 18, 36] by rfl,
    N_1_2_4_8_16_18_24, N_1_2_4_8_16_18_32, N_1_2_4_8_16_18_22, N_1_2_4_8_16_18_26, N_1_2_4_8_16_18_34, N_1_2_4_8_16_18_36]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_20_22 : search 11034 9 [1, 2, 4, 8, 16, 20, 22] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_20_24 : search 11034 9 [1, 2, 4, 8, 16, 20, 24] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_20_28 : search 11034 9 [1, 2, 4, 8, 16, 20, 28] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_20_32 : search 11034 9 [1, 2, 4, 8, 16, 20, 32] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_20_36 : search 11034 9 [1, 2, 4, 8, 16, 20, 36] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_20_40_44 : search 11034 8 [1, 2, 4, 8, 16, 20, 40, 44] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_20_40_48 : search 11034 8 [1, 2, 4, 8, 16, 20, 40, 48] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_20_40_56 : search 11034 8 [1, 2, 4, 8, 16, 20, 40, 56] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_20_40_60 : search 11034 8 [1, 2, 4, 8, 16, 20, 40, 60] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_20_40_80_88 : search 11034 7 [1, 2, 4, 8, 16, 20, 40, 80, 88] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_20_40_80_96 : search 11034 7 [1, 2, 4, 8, 16, 20, 40, 80, 96] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_20_40_80_100 : search 11034 7 [1, 2, 4, 8, 16, 20, 40, 80, 100] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_20_40_80_120 : search 11034 7 [1, 2, 4, 8, 16, 20, 40, 80, 120] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_20_40_80_160 : search 11034 7 [1, 2, 4, 8, 16, 20, 40, 80, 160] = false := by decide +kernel

private theorem N_1_2_4_8_16_20_40_80_candidates :
    candidates 11034 7 80 [1, 2, 4, 8, 16, 20, 40, 80] = [88, 96, 100, 120, 160] := by decide
theorem N_1_2_4_8_16_20_40_80 : search 11034 8 [1, 2, 4, 8, 16, 20, 40, 80] = false := by
  rw [search_step (target := 11034) (r := 7) (last := 80)
    (c := [1, 2, 4, 8, 16, 20, 40, 80]) (by decide) (by decide) (by decide), N_1_2_4_8_16_20_40_80_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 20, 40, 80] ++ [88] = [1, 2, 4, 8, 16, 20, 40, 80, 88] by rfl,
    show [1, 2, 4, 8, 16, 20, 40, 80] ++ [96] = [1, 2, 4, 8, 16, 20, 40, 80, 96] by rfl,
    show [1, 2, 4, 8, 16, 20, 40, 80] ++ [100] = [1, 2, 4, 8, 16, 20, 40, 80, 100] by rfl,
    show [1, 2, 4, 8, 16, 20, 40, 80] ++ [120] = [1, 2, 4, 8, 16, 20, 40, 80, 120] by rfl,
    show [1, 2, 4, 8, 16, 20, 40, 80] ++ [160] = [1, 2, 4, 8, 16, 20, 40, 80, 160] by rfl,
    N_1_2_4_8_16_20_40_80_88, N_1_2_4_8_16_20_40_80_96, N_1_2_4_8_16_20_40_80_100, N_1_2_4_8_16_20_40_80_120, N_1_2_4_8_16_20_40_80_160]
  rfl

private theorem N_1_2_4_8_16_20_40_candidates :
    candidates 11034 8 40 [1, 2, 4, 8, 16, 20, 40] = [44, 48, 56, 60, 80] := by decide
theorem N_1_2_4_8_16_20_40 : search 11034 9 [1, 2, 4, 8, 16, 20, 40] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 40)
    (c := [1, 2, 4, 8, 16, 20, 40]) (by decide) (by decide) (by decide), N_1_2_4_8_16_20_40_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 20, 40] ++ [44] = [1, 2, 4, 8, 16, 20, 40, 44] by rfl,
    show [1, 2, 4, 8, 16, 20, 40] ++ [48] = [1, 2, 4, 8, 16, 20, 40, 48] by rfl,
    show [1, 2, 4, 8, 16, 20, 40] ++ [56] = [1, 2, 4, 8, 16, 20, 40, 56] by rfl,
    show [1, 2, 4, 8, 16, 20, 40] ++ [60] = [1, 2, 4, 8, 16, 20, 40, 60] by rfl,
    show [1, 2, 4, 8, 16, 20, 40] ++ [80] = [1, 2, 4, 8, 16, 20, 40, 80] by rfl,
    N_1_2_4_8_16_20_40_44, N_1_2_4_8_16_20_40_48, N_1_2_4_8_16_20_40_56, N_1_2_4_8_16_20_40_60, N_1_2_4_8_16_20_40_80]
  rfl

private theorem N_1_2_4_8_16_20_candidates :
    candidates 11034 9 20 [1, 2, 4, 8, 16, 20] = [32, 22, 24, 28, 36, 40] := by decide
theorem N_1_2_4_8_16_20 : search 11034 10 [1, 2, 4, 8, 16, 20] = false := by
  rw [search_step (target := 11034) (r := 9) (last := 20)
    (c := [1, 2, 4, 8, 16, 20]) (by decide) (by decide) (by decide), N_1_2_4_8_16_20_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 20] ++ [32] = [1, 2, 4, 8, 16, 20, 32] by rfl,
    show [1, 2, 4, 8, 16, 20] ++ [22] = [1, 2, 4, 8, 16, 20, 22] by rfl,
    show [1, 2, 4, 8, 16, 20] ++ [24] = [1, 2, 4, 8, 16, 20, 24] by rfl,
    show [1, 2, 4, 8, 16, 20] ++ [28] = [1, 2, 4, 8, 16, 20, 28] by rfl,
    show [1, 2, 4, 8, 16, 20] ++ [36] = [1, 2, 4, 8, 16, 20, 36] by rfl,
    show [1, 2, 4, 8, 16, 20] ++ [40] = [1, 2, 4, 8, 16, 20, 40] by rfl,
    N_1_2_4_8_16_20_32, N_1_2_4_8_16_20_22, N_1_2_4_8_16_20_24, N_1_2_4_8_16_20_28, N_1_2_4_8_16_20_36, N_1_2_4_8_16_20_40]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_25 : search 11034 9 [1, 2, 4, 8, 16, 24, 25] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_26 : search 11034 9 [1, 2, 4, 8, 16, 24, 26] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_28 : search 11034 9 [1, 2, 4, 8, 16, 24, 28] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_32 : search 11034 9 [1, 2, 4, 8, 16, 24, 32] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_40_44 : search 11034 8 [1, 2, 4, 8, 16, 24, 40, 44] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_40_48 : search 11034 8 [1, 2, 4, 8, 16, 24, 40, 48] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_40_56 : search 11034 8 [1, 2, 4, 8, 16, 24, 40, 56] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_40_64 : search 11034 8 [1, 2, 4, 8, 16, 24, 40, 64] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_40_80_88 : search 11034 7 [1, 2, 4, 8, 16, 24, 40, 80, 88] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_40_80_96 : search 11034 7 [1, 2, 4, 8, 16, 24, 40, 80, 96] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_40_80_104 : search 11034 7 [1, 2, 4, 8, 16, 24, 40, 80, 104] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_40_80_120 : search 11034 7 [1, 2, 4, 8, 16, 24, 40, 80, 120] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_40_80_160 : search 11034 7 [1, 2, 4, 8, 16, 24, 40, 80, 160] = false := by decide +kernel

private theorem N_1_2_4_8_16_24_40_80_candidates :
    candidates 11034 7 80 [1, 2, 4, 8, 16, 24, 40, 80] = [88, 96, 104, 120, 160] := by decide
theorem N_1_2_4_8_16_24_40_80 : search 11034 8 [1, 2, 4, 8, 16, 24, 40, 80] = false := by
  rw [search_step (target := 11034) (r := 7) (last := 80)
    (c := [1, 2, 4, 8, 16, 24, 40, 80]) (by decide) (by decide) (by decide), N_1_2_4_8_16_24_40_80_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 24, 40, 80] ++ [88] = [1, 2, 4, 8, 16, 24, 40, 80, 88] by rfl,
    show [1, 2, 4, 8, 16, 24, 40, 80] ++ [96] = [1, 2, 4, 8, 16, 24, 40, 80, 96] by rfl,
    show [1, 2, 4, 8, 16, 24, 40, 80] ++ [104] = [1, 2, 4, 8, 16, 24, 40, 80, 104] by rfl,
    show [1, 2, 4, 8, 16, 24, 40, 80] ++ [120] = [1, 2, 4, 8, 16, 24, 40, 80, 120] by rfl,
    show [1, 2, 4, 8, 16, 24, 40, 80] ++ [160] = [1, 2, 4, 8, 16, 24, 40, 80, 160] by rfl,
    N_1_2_4_8_16_24_40_80_88, N_1_2_4_8_16_24_40_80_96, N_1_2_4_8_16_24_40_80_104, N_1_2_4_8_16_24_40_80_120, N_1_2_4_8_16_24_40_80_160]
  rfl

private theorem N_1_2_4_8_16_24_40_candidates :
    candidates 11034 8 40 [1, 2, 4, 8, 16, 24, 40] = [44, 48, 56, 64, 80] := by decide
theorem N_1_2_4_8_16_24_40 : search 11034 9 [1, 2, 4, 8, 16, 24, 40] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 40)
    (c := [1, 2, 4, 8, 16, 24, 40]) (by decide) (by decide) (by decide), N_1_2_4_8_16_24_40_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 24, 40] ++ [44] = [1, 2, 4, 8, 16, 24, 40, 44] by rfl,
    show [1, 2, 4, 8, 16, 24, 40] ++ [48] = [1, 2, 4, 8, 16, 24, 40, 48] by rfl,
    show [1, 2, 4, 8, 16, 24, 40] ++ [56] = [1, 2, 4, 8, 16, 24, 40, 56] by rfl,
    show [1, 2, 4, 8, 16, 24, 40] ++ [64] = [1, 2, 4, 8, 16, 24, 40, 64] by rfl,
    show [1, 2, 4, 8, 16, 24, 40] ++ [80] = [1, 2, 4, 8, 16, 24, 40, 80] by rfl,
    N_1_2_4_8_16_24_40_44, N_1_2_4_8_16_24_40_48, N_1_2_4_8_16_24_40_56, N_1_2_4_8_16_24_40_64, N_1_2_4_8_16_24_40_80]
  rfl

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_49 : search 11034 8 [1, 2, 4, 8, 16, 24, 48, 49] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_50 : search 11034 8 [1, 2, 4, 8, 16, 24, 48, 50] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_52 : search 11034 8 [1, 2, 4, 8, 16, 24, 48, 52] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_56 : search 11034 8 [1, 2, 4, 8, 16, 24, 48, 56] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_64 : search 11034 8 [1, 2, 4, 8, 16, 24, 48, 64] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_72 : search 11034 8 [1, 2, 4, 8, 16, 24, 48, 72] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_97 : search 11034 7 [1, 2, 4, 8, 16, 24, 48, 96, 97] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_98 : search 11034 7 [1, 2, 4, 8, 16, 24, 48, 96, 98] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_100 : search 11034 7 [1, 2, 4, 8, 16, 24, 48, 96, 100] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_104 : search 11034 7 [1, 2, 4, 8, 16, 24, 48, 96, 104] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_112 : search 11034 7 [1, 2, 4, 8, 16, 24, 48, 96, 112] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_120 : search 11034 7 [1, 2, 4, 8, 16, 24, 48, 96, 120] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_144 : search 11034 7 [1, 2, 4, 8, 16, 24, 48, 96, 144] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_193 : search 11034 6 [1, 2, 4, 8, 16, 24, 48, 96, 192, 193] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_194 : search 11034 6 [1, 2, 4, 8, 16, 24, 48, 96, 192, 194] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_196 : search 11034 6 [1, 2, 4, 8, 16, 24, 48, 96, 192, 196] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_200 : search 11034 6 [1, 2, 4, 8, 16, 24, 48, 96, 192, 200] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_208 : search 11034 6 [1, 2, 4, 8, 16, 24, 48, 96, 192, 208] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_216 : search 11034 6 [1, 2, 4, 8, 16, 24, 48, 96, 192, 216] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_240 : search 11034 6 [1, 2, 4, 8, 16, 24, 48, 96, 192, 240] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_288 : search 11034 6 [1, 2, 4, 8, 16, 24, 48, 96, 192, 288] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_385 : search 11034 5 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 385] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_386 : search 11034 5 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 386] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_388 : search 11034 5 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 388] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_392 : search 11034 5 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 392] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_400 : search 11034 5 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 400] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_408 : search 11034 5 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 408] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_432 : search 11034 5 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 432] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_480 : search 11034 5 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 480] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_576 : search 11034 5 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 576] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_769 : search 11034 4 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 769] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_770 : search 11034 4 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 770] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_772 : search 11034 4 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 772] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_776 : search 11034 4 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 776] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_784 : search 11034 4 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 784] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_792 : search 11034 4 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 792] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_816 : search 11034 4 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 816] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_864 : search 11034 4 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 864] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_960 : search 11034 4 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 960] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_1152 : search 11034 4 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1152] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_1536_1537 : search 11034 3 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1537] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_1536_1538 : search 11034 3 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1538] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_1536_1540 : search 11034 3 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1540] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_1536_1544 : search 11034 3 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1544] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_1536_1552 : search 11034 3 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1552] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_1536_1560 : search 11034 3 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1560] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_1536_1584 : search 11034 3 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1584] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_1536_1632 : search 11034 3 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1632] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_1536_1728 : search 11034 3 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1728] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_1536_1920 : search 11034 3 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1920] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_1536_2304 : search 11034 3 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 2304] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_24_48_96_192_384_768_1536_3072 : search 11034 3 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 3072] = false := by decide +kernel

private theorem N_1_2_4_8_16_24_48_96_192_384_768_1536_candidates :
    candidates 11034 3 1536 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] = [1537, 1538, 1540, 1544, 1552, 1560, 1584, 1632, 1728, 1920, 2304, 3072] := by decide
theorem N_1_2_4_8_16_24_48_96_192_384_768_1536 : search 11034 4 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] = false := by
  rw [search_step (target := 11034) (r := 3) (last := 1536)
    (c := [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536]) (by decide) (by decide) (by decide), N_1_2_4_8_16_24_48_96_192_384_768_1536_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] ++ [1537] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1537] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] ++ [1538] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1538] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] ++ [1540] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1540] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] ++ [1544] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1544] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] ++ [1552] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1552] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] ++ [1560] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1560] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] ++ [1584] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1584] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] ++ [1632] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1632] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] ++ [1728] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1728] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] ++ [1920] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 1920] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] ++ [2304] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 2304] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] ++ [3072] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536, 3072] by rfl,
    N_1_2_4_8_16_24_48_96_192_384_768_1536_1537, N_1_2_4_8_16_24_48_96_192_384_768_1536_1538, N_1_2_4_8_16_24_48_96_192_384_768_1536_1540, N_1_2_4_8_16_24_48_96_192_384_768_1536_1544, N_1_2_4_8_16_24_48_96_192_384_768_1536_1552, N_1_2_4_8_16_24_48_96_192_384_768_1536_1560, N_1_2_4_8_16_24_48_96_192_384_768_1536_1584, N_1_2_4_8_16_24_48_96_192_384_768_1536_1632, N_1_2_4_8_16_24_48_96_192_384_768_1536_1728, N_1_2_4_8_16_24_48_96_192_384_768_1536_1920, N_1_2_4_8_16_24_48_96_192_384_768_1536_2304, N_1_2_4_8_16_24_48_96_192_384_768_1536_3072]
  rfl

private theorem N_1_2_4_8_16_24_48_96_192_384_768_candidates :
    candidates 11034 4 768 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768] = [769, 770, 772, 776, 784, 792, 816, 864, 960, 1152, 1536] := by decide
theorem N_1_2_4_8_16_24_48_96_192_384_768 : search 11034 5 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768] = false := by
  rw [search_step (target := 11034) (r := 4) (last := 768)
    (c := [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768]) (by decide) (by decide) (by decide), N_1_2_4_8_16_24_48_96_192_384_768_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768] ++ [769] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 769] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768] ++ [770] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 770] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768] ++ [772] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 772] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768] ++ [776] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 776] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768] ++ [784] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 784] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768] ++ [792] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 792] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768] ++ [816] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 816] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768] ++ [864] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 864] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768] ++ [960] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 960] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768] ++ [1152] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1152] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768] ++ [1536] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768, 1536] by rfl,
    N_1_2_4_8_16_24_48_96_192_384_768_769, N_1_2_4_8_16_24_48_96_192_384_768_770, N_1_2_4_8_16_24_48_96_192_384_768_772, N_1_2_4_8_16_24_48_96_192_384_768_776, N_1_2_4_8_16_24_48_96_192_384_768_784, N_1_2_4_8_16_24_48_96_192_384_768_792, N_1_2_4_8_16_24_48_96_192_384_768_816, N_1_2_4_8_16_24_48_96_192_384_768_864, N_1_2_4_8_16_24_48_96_192_384_768_960, N_1_2_4_8_16_24_48_96_192_384_768_1152, N_1_2_4_8_16_24_48_96_192_384_768_1536]
  rfl

private theorem N_1_2_4_8_16_24_48_96_192_384_candidates :
    candidates 11034 5 384 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384] = [385, 386, 388, 392, 400, 408, 432, 480, 576, 768] := by decide
theorem N_1_2_4_8_16_24_48_96_192_384 : search 11034 6 [1, 2, 4, 8, 16, 24, 48, 96, 192, 384] = false := by
  rw [search_step (target := 11034) (r := 5) (last := 384)
    (c := [1, 2, 4, 8, 16, 24, 48, 96, 192, 384]) (by decide) (by decide) (by decide), N_1_2_4_8_16_24_48_96_192_384_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384] ++ [385] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 385] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384] ++ [386] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 386] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384] ++ [388] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 388] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384] ++ [392] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 392] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384] ++ [400] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 400] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384] ++ [408] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 408] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384] ++ [432] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 432] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384] ++ [480] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 480] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384] ++ [576] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 576] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192, 384] ++ [768] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384, 768] by rfl,
    N_1_2_4_8_16_24_48_96_192_384_385, N_1_2_4_8_16_24_48_96_192_384_386, N_1_2_4_8_16_24_48_96_192_384_388, N_1_2_4_8_16_24_48_96_192_384_392, N_1_2_4_8_16_24_48_96_192_384_400, N_1_2_4_8_16_24_48_96_192_384_408, N_1_2_4_8_16_24_48_96_192_384_432, N_1_2_4_8_16_24_48_96_192_384_480, N_1_2_4_8_16_24_48_96_192_384_576, N_1_2_4_8_16_24_48_96_192_384_768]
  rfl

private theorem N_1_2_4_8_16_24_48_96_192_candidates :
    candidates 11034 6 192 [1, 2, 4, 8, 16, 24, 48, 96, 192] = [193, 194, 196, 200, 208, 216, 240, 288, 384] := by decide
theorem N_1_2_4_8_16_24_48_96_192 : search 11034 7 [1, 2, 4, 8, 16, 24, 48, 96, 192] = false := by
  rw [search_step (target := 11034) (r := 6) (last := 192)
    (c := [1, 2, 4, 8, 16, 24, 48, 96, 192]) (by decide) (by decide) (by decide), N_1_2_4_8_16_24_48_96_192_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 24, 48, 96, 192] ++ [193] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 193] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192] ++ [194] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 194] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192] ++ [196] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 196] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192] ++ [200] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 200] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192] ++ [208] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 208] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192] ++ [216] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 216] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192] ++ [240] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 240] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192] ++ [288] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 288] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96, 192] ++ [384] = [1, 2, 4, 8, 16, 24, 48, 96, 192, 384] by rfl,
    N_1_2_4_8_16_24_48_96_192_193, N_1_2_4_8_16_24_48_96_192_194, N_1_2_4_8_16_24_48_96_192_196, N_1_2_4_8_16_24_48_96_192_200, N_1_2_4_8_16_24_48_96_192_208, N_1_2_4_8_16_24_48_96_192_216, N_1_2_4_8_16_24_48_96_192_240, N_1_2_4_8_16_24_48_96_192_288, N_1_2_4_8_16_24_48_96_192_384]
  rfl

private theorem N_1_2_4_8_16_24_48_96_candidates :
    candidates 11034 7 96 [1, 2, 4, 8, 16, 24, 48, 96] = [97, 98, 100, 104, 112, 120, 144, 192] := by decide
theorem N_1_2_4_8_16_24_48_96 : search 11034 8 [1, 2, 4, 8, 16, 24, 48, 96] = false := by
  rw [search_step (target := 11034) (r := 7) (last := 96)
    (c := [1, 2, 4, 8, 16, 24, 48, 96]) (by decide) (by decide) (by decide), N_1_2_4_8_16_24_48_96_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 24, 48, 96] ++ [97] = [1, 2, 4, 8, 16, 24, 48, 96, 97] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96] ++ [98] = [1, 2, 4, 8, 16, 24, 48, 96, 98] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96] ++ [100] = [1, 2, 4, 8, 16, 24, 48, 96, 100] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96] ++ [104] = [1, 2, 4, 8, 16, 24, 48, 96, 104] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96] ++ [112] = [1, 2, 4, 8, 16, 24, 48, 96, 112] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96] ++ [120] = [1, 2, 4, 8, 16, 24, 48, 96, 120] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96] ++ [144] = [1, 2, 4, 8, 16, 24, 48, 96, 144] by rfl,
    show [1, 2, 4, 8, 16, 24, 48, 96] ++ [192] = [1, 2, 4, 8, 16, 24, 48, 96, 192] by rfl,
    N_1_2_4_8_16_24_48_96_97, N_1_2_4_8_16_24_48_96_98, N_1_2_4_8_16_24_48_96_100, N_1_2_4_8_16_24_48_96_104, N_1_2_4_8_16_24_48_96_112, N_1_2_4_8_16_24_48_96_120, N_1_2_4_8_16_24_48_96_144, N_1_2_4_8_16_24_48_96_192]
  rfl

private theorem N_1_2_4_8_16_24_48_candidates :
    candidates 11034 8 48 [1, 2, 4, 8, 16, 24, 48] = [49, 50, 52, 56, 64, 72, 96] := by decide
theorem N_1_2_4_8_16_24_48 : search 11034 9 [1, 2, 4, 8, 16, 24, 48] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 48)
    (c := [1, 2, 4, 8, 16, 24, 48]) (by decide) (by decide) (by decide), N_1_2_4_8_16_24_48_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 24, 48] ++ [49] = [1, 2, 4, 8, 16, 24, 48, 49] by rfl,
    show [1, 2, 4, 8, 16, 24, 48] ++ [50] = [1, 2, 4, 8, 16, 24, 48, 50] by rfl,
    show [1, 2, 4, 8, 16, 24, 48] ++ [52] = [1, 2, 4, 8, 16, 24, 48, 52] by rfl,
    show [1, 2, 4, 8, 16, 24, 48] ++ [56] = [1, 2, 4, 8, 16, 24, 48, 56] by rfl,
    show [1, 2, 4, 8, 16, 24, 48] ++ [64] = [1, 2, 4, 8, 16, 24, 48, 64] by rfl,
    show [1, 2, 4, 8, 16, 24, 48] ++ [72] = [1, 2, 4, 8, 16, 24, 48, 72] by rfl,
    show [1, 2, 4, 8, 16, 24, 48] ++ [96] = [1, 2, 4, 8, 16, 24, 48, 96] by rfl,
    N_1_2_4_8_16_24_48_49, N_1_2_4_8_16_24_48_50, N_1_2_4_8_16_24_48_52, N_1_2_4_8_16_24_48_56, N_1_2_4_8_16_24_48_64, N_1_2_4_8_16_24_48_72, N_1_2_4_8_16_24_48_96]
  rfl

private theorem N_1_2_4_8_16_24_candidates :
    candidates 11034 9 24 [1, 2, 4, 8, 16, 24] = [25, 26, 28, 32, 40, 48] := by decide
theorem N_1_2_4_8_16_24 : search 11034 10 [1, 2, 4, 8, 16, 24] = false := by
  rw [search_step (target := 11034) (r := 9) (last := 24)
    (c := [1, 2, 4, 8, 16, 24]) (by decide) (by decide) (by decide), N_1_2_4_8_16_24_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 24] ++ [25] = [1, 2, 4, 8, 16, 24, 25] by rfl,
    show [1, 2, 4, 8, 16, 24] ++ [26] = [1, 2, 4, 8, 16, 24, 26] by rfl,
    show [1, 2, 4, 8, 16, 24] ++ [28] = [1, 2, 4, 8, 16, 24, 28] by rfl,
    show [1, 2, 4, 8, 16, 24] ++ [32] = [1, 2, 4, 8, 16, 24, 32] by rfl,
    show [1, 2, 4, 8, 16, 24] ++ [40] = [1, 2, 4, 8, 16, 24, 40] by rfl,
    show [1, 2, 4, 8, 16, 24] ++ [48] = [1, 2, 4, 8, 16, 24, 48] by rfl,
    N_1_2_4_8_16_24_25, N_1_2_4_8_16_24_26, N_1_2_4_8_16_24_28, N_1_2_4_8_16_24_32, N_1_2_4_8_16_24_40, N_1_2_4_8_16_24_48]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_33 : search 11034 9 [1, 2, 4, 8, 16, 32, 33] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_34 : search 11034 9 [1, 2, 4, 8, 16, 32, 34] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_36_44 : search 11034 8 [1, 2, 4, 8, 16, 32, 36, 44] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_36_48 : search 11034 8 [1, 2, 4, 8, 16, 32, 36, 48] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_36_52 : search 11034 8 [1, 2, 4, 8, 16, 32, 36, 52] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_36_64 : search 11034 8 [1, 2, 4, 8, 16, 32, 36, 64] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_36_68 : search 11034 8 [1, 2, 4, 8, 16, 32, 36, 68] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_36_72 : search 11034 8 [1, 2, 4, 8, 16, 32, 36, 72] = false := by decide +kernel

private theorem N_1_2_4_8_16_32_36_candidates :
    candidates 11034 8 36 [1, 2, 4, 8, 16, 32, 36] = [48, 64, 44, 52, 68, 72] := by decide
theorem N_1_2_4_8_16_32_36 : search 11034 9 [1, 2, 4, 8, 16, 32, 36] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 36)
    (c := [1, 2, 4, 8, 16, 32, 36]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_36_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 36] ++ [48] = [1, 2, 4, 8, 16, 32, 36, 48] by rfl,
    show [1, 2, 4, 8, 16, 32, 36] ++ [64] = [1, 2, 4, 8, 16, 32, 36, 64] by rfl,
    show [1, 2, 4, 8, 16, 32, 36] ++ [44] = [1, 2, 4, 8, 16, 32, 36, 44] by rfl,
    show [1, 2, 4, 8, 16, 32, 36] ++ [52] = [1, 2, 4, 8, 16, 32, 36, 52] by rfl,
    show [1, 2, 4, 8, 16, 32, 36] ++ [68] = [1, 2, 4, 8, 16, 32, 36, 68] by rfl,
    show [1, 2, 4, 8, 16, 32, 36] ++ [72] = [1, 2, 4, 8, 16, 32, 36, 72] by rfl,
    N_1_2_4_8_16_32_36_48, N_1_2_4_8_16_32_36_64, N_1_2_4_8_16_32_36_44, N_1_2_4_8_16_32_36_52, N_1_2_4_8_16_32_36_68, N_1_2_4_8_16_32_36_72]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_40_44 : search 11034 8 [1, 2, 4, 8, 16, 32, 40, 44] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_40_48 : search 11034 8 [1, 2, 4, 8, 16, 32, 40, 48] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_40_56 : search 11034 8 [1, 2, 4, 8, 16, 32, 40, 56] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_40_64 : search 11034 8 [1, 2, 4, 8, 16, 32, 40, 64] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_40_72 : search 11034 8 [1, 2, 4, 8, 16, 32, 40, 72] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_40_80_88 : search 11034 7 [1, 2, 4, 8, 16, 32, 40, 80, 88] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_40_80_96 : search 11034 7 [1, 2, 4, 8, 16, 32, 40, 80, 96] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_40_80_112 : search 11034 7 [1, 2, 4, 8, 16, 32, 40, 80, 112] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_40_80_120 : search 11034 7 [1, 2, 4, 8, 16, 32, 40, 80, 120] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_40_80_160 : search 11034 7 [1, 2, 4, 8, 16, 32, 40, 80, 160] = false := by decide +kernel

private theorem N_1_2_4_8_16_32_40_80_candidates :
    candidates 11034 7 80 [1, 2, 4, 8, 16, 32, 40, 80] = [88, 96, 112, 120, 160] := by decide
theorem N_1_2_4_8_16_32_40_80 : search 11034 8 [1, 2, 4, 8, 16, 32, 40, 80] = false := by
  rw [search_step (target := 11034) (r := 7) (last := 80)
    (c := [1, 2, 4, 8, 16, 32, 40, 80]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_40_80_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 40, 80] ++ [88] = [1, 2, 4, 8, 16, 32, 40, 80, 88] by rfl,
    show [1, 2, 4, 8, 16, 32, 40, 80] ++ [96] = [1, 2, 4, 8, 16, 32, 40, 80, 96] by rfl,
    show [1, 2, 4, 8, 16, 32, 40, 80] ++ [112] = [1, 2, 4, 8, 16, 32, 40, 80, 112] by rfl,
    show [1, 2, 4, 8, 16, 32, 40, 80] ++ [120] = [1, 2, 4, 8, 16, 32, 40, 80, 120] by rfl,
    show [1, 2, 4, 8, 16, 32, 40, 80] ++ [160] = [1, 2, 4, 8, 16, 32, 40, 80, 160] by rfl,
    N_1_2_4_8_16_32_40_80_88, N_1_2_4_8_16_32_40_80_96, N_1_2_4_8_16_32_40_80_112, N_1_2_4_8_16_32_40_80_120, N_1_2_4_8_16_32_40_80_160]
  rfl

private theorem N_1_2_4_8_16_32_40_candidates :
    candidates 11034 8 40 [1, 2, 4, 8, 16, 32, 40] = [64, 44, 48, 56, 72, 80] := by decide
theorem N_1_2_4_8_16_32_40 : search 11034 9 [1, 2, 4, 8, 16, 32, 40] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 40)
    (c := [1, 2, 4, 8, 16, 32, 40]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_40_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 40] ++ [64] = [1, 2, 4, 8, 16, 32, 40, 64] by rfl,
    show [1, 2, 4, 8, 16, 32, 40] ++ [44] = [1, 2, 4, 8, 16, 32, 40, 44] by rfl,
    show [1, 2, 4, 8, 16, 32, 40] ++ [48] = [1, 2, 4, 8, 16, 32, 40, 48] by rfl,
    show [1, 2, 4, 8, 16, 32, 40] ++ [56] = [1, 2, 4, 8, 16, 32, 40, 56] by rfl,
    show [1, 2, 4, 8, 16, 32, 40] ++ [72] = [1, 2, 4, 8, 16, 32, 40, 72] by rfl,
    show [1, 2, 4, 8, 16, 32, 40] ++ [80] = [1, 2, 4, 8, 16, 32, 40, 80] by rfl,
    N_1_2_4_8_16_32_40_64, N_1_2_4_8_16_32_40_44, N_1_2_4_8_16_32_40_48, N_1_2_4_8_16_32_40_56, N_1_2_4_8_16_32_40_72, N_1_2_4_8_16_32_40_80]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_49 : search 11034 8 [1, 2, 4, 8, 16, 32, 48, 49] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_50 : search 11034 8 [1, 2, 4, 8, 16, 32, 48, 50] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_52 : search 11034 8 [1, 2, 4, 8, 16, 32, 48, 52] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_56 : search 11034 8 [1, 2, 4, 8, 16, 32, 48, 56] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_64 : search 11034 8 [1, 2, 4, 8, 16, 32, 48, 64] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_80_88 : search 11034 7 [1, 2, 4, 8, 16, 32, 48, 80, 88] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_80_96 : search 11034 7 [1, 2, 4, 8, 16, 32, 48, 80, 96] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_80_112 : search 11034 7 [1, 2, 4, 8, 16, 32, 48, 80, 112] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_80_128 : search 11034 7 [1, 2, 4, 8, 16, 32, 48, 80, 128] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_80_160 : search 11034 7 [1, 2, 4, 8, 16, 32, 48, 80, 160] = false := by decide +kernel

private theorem N_1_2_4_8_16_32_48_80_candidates :
    candidates 11034 7 80 [1, 2, 4, 8, 16, 32, 48, 80] = [88, 96, 112, 128, 160] := by decide
theorem N_1_2_4_8_16_32_48_80 : search 11034 8 [1, 2, 4, 8, 16, 32, 48, 80] = false := by
  rw [search_step (target := 11034) (r := 7) (last := 80)
    (c := [1, 2, 4, 8, 16, 32, 48, 80]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_48_80_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 48, 80] ++ [88] = [1, 2, 4, 8, 16, 32, 48, 80, 88] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 80] ++ [96] = [1, 2, 4, 8, 16, 32, 48, 80, 96] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 80] ++ [112] = [1, 2, 4, 8, 16, 32, 48, 80, 112] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 80] ++ [128] = [1, 2, 4, 8, 16, 32, 48, 80, 128] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 80] ++ [160] = [1, 2, 4, 8, 16, 32, 48, 80, 160] by rfl,
    N_1_2_4_8_16_32_48_80_88, N_1_2_4_8_16_32_48_80_96, N_1_2_4_8_16_32_48_80_112, N_1_2_4_8_16_32_48_80_128, N_1_2_4_8_16_32_48_80_160]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_97 : search 11034 7 [1, 2, 4, 8, 16, 32, 48, 96, 97] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_98 : search 11034 7 [1, 2, 4, 8, 16, 32, 48, 96, 98] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_100 : search 11034 7 [1, 2, 4, 8, 16, 32, 48, 96, 100] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_104 : search 11034 7 [1, 2, 4, 8, 16, 32, 48, 96, 104] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_112 : search 11034 7 [1, 2, 4, 8, 16, 32, 48, 96, 112] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_128 : search 11034 7 [1, 2, 4, 8, 16, 32, 48, 96, 128] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_144 : search 11034 7 [1, 2, 4, 8, 16, 32, 48, 96, 144] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_193 : search 11034 6 [1, 2, 4, 8, 16, 32, 48, 96, 192, 193] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_194 : search 11034 6 [1, 2, 4, 8, 16, 32, 48, 96, 192, 194] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_196 : search 11034 6 [1, 2, 4, 8, 16, 32, 48, 96, 192, 196] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_200 : search 11034 6 [1, 2, 4, 8, 16, 32, 48, 96, 192, 200] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_208 : search 11034 6 [1, 2, 4, 8, 16, 32, 48, 96, 192, 208] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_224 : search 11034 6 [1, 2, 4, 8, 16, 32, 48, 96, 192, 224] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_240 : search 11034 6 [1, 2, 4, 8, 16, 32, 48, 96, 192, 240] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_288 : search 11034 6 [1, 2, 4, 8, 16, 32, 48, 96, 192, 288] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_385 : search 11034 5 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 385] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_386 : search 11034 5 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 386] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_388 : search 11034 5 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 388] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_392 : search 11034 5 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 392] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_400 : search 11034 5 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 400] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_416 : search 11034 5 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 416] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_432 : search 11034 5 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 432] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_480 : search 11034 5 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 480] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_576 : search 11034 5 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 576] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_769 : search 11034 4 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 769] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_770 : search 11034 4 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 770] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_772 : search 11034 4 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 772] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_776 : search 11034 4 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 776] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_784 : search 11034 4 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 784] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_800 : search 11034 4 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 800] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_816 : search 11034 4 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 816] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_864 : search 11034 4 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 864] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_960 : search 11034 4 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 960] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_1152 : search 11034 4 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1152] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_1536_1537 : search 11034 3 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1537] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_1536_1538 : search 11034 3 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1538] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_1536_1540 : search 11034 3 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1540] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_1536_1544 : search 11034 3 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1544] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_1536_1552 : search 11034 3 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1552] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_1536_1568 : search 11034 3 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1568] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_1536_1584 : search 11034 3 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1584] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_1536_1632 : search 11034 3 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1632] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_1536_1728 : search 11034 3 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1728] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_1536_1920 : search 11034 3 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1920] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_1536_2304 : search 11034 3 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 2304] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_48_96_192_384_768_1536_3072 : search 11034 3 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 3072] = false := by decide +kernel

private theorem N_1_2_4_8_16_32_48_96_192_384_768_1536_candidates :
    candidates 11034 3 1536 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] = [1537, 1538, 1540, 1544, 1552, 1568, 1584, 1632, 1728, 1920, 2304, 3072] := by decide
theorem N_1_2_4_8_16_32_48_96_192_384_768_1536 : search 11034 4 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] = false := by
  rw [search_step (target := 11034) (r := 3) (last := 1536)
    (c := [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_48_96_192_384_768_1536_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] ++ [1537] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1537] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] ++ [1538] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1538] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] ++ [1540] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1540] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] ++ [1544] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1544] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] ++ [1552] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1552] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] ++ [1568] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1568] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] ++ [1584] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1584] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] ++ [1632] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1632] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] ++ [1728] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1728] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] ++ [1920] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 1920] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] ++ [2304] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 2304] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] ++ [3072] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536, 3072] by rfl,
    N_1_2_4_8_16_32_48_96_192_384_768_1536_1537, N_1_2_4_8_16_32_48_96_192_384_768_1536_1538, N_1_2_4_8_16_32_48_96_192_384_768_1536_1540, N_1_2_4_8_16_32_48_96_192_384_768_1536_1544, N_1_2_4_8_16_32_48_96_192_384_768_1536_1552, N_1_2_4_8_16_32_48_96_192_384_768_1536_1568, N_1_2_4_8_16_32_48_96_192_384_768_1536_1584, N_1_2_4_8_16_32_48_96_192_384_768_1536_1632, N_1_2_4_8_16_32_48_96_192_384_768_1536_1728, N_1_2_4_8_16_32_48_96_192_384_768_1536_1920, N_1_2_4_8_16_32_48_96_192_384_768_1536_2304, N_1_2_4_8_16_32_48_96_192_384_768_1536_3072]
  rfl

private theorem N_1_2_4_8_16_32_48_96_192_384_768_candidates :
    candidates 11034 4 768 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768] = [769, 770, 772, 776, 784, 800, 816, 864, 960, 1152, 1536] := by decide
theorem N_1_2_4_8_16_32_48_96_192_384_768 : search 11034 5 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768] = false := by
  rw [search_step (target := 11034) (r := 4) (last := 768)
    (c := [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_48_96_192_384_768_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768] ++ [769] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 769] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768] ++ [770] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 770] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768] ++ [772] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 772] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768] ++ [776] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 776] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768] ++ [784] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 784] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768] ++ [800] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 800] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768] ++ [816] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 816] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768] ++ [864] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 864] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768] ++ [960] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 960] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768] ++ [1152] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1152] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768] ++ [1536] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768, 1536] by rfl,
    N_1_2_4_8_16_32_48_96_192_384_768_769, N_1_2_4_8_16_32_48_96_192_384_768_770, N_1_2_4_8_16_32_48_96_192_384_768_772, N_1_2_4_8_16_32_48_96_192_384_768_776, N_1_2_4_8_16_32_48_96_192_384_768_784, N_1_2_4_8_16_32_48_96_192_384_768_800, N_1_2_4_8_16_32_48_96_192_384_768_816, N_1_2_4_8_16_32_48_96_192_384_768_864, N_1_2_4_8_16_32_48_96_192_384_768_960, N_1_2_4_8_16_32_48_96_192_384_768_1152, N_1_2_4_8_16_32_48_96_192_384_768_1536]
  rfl

private theorem N_1_2_4_8_16_32_48_96_192_384_candidates :
    candidates 11034 5 384 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384] = [385, 386, 388, 392, 400, 416, 432, 480, 576, 768] := by decide
theorem N_1_2_4_8_16_32_48_96_192_384 : search 11034 6 [1, 2, 4, 8, 16, 32, 48, 96, 192, 384] = false := by
  rw [search_step (target := 11034) (r := 5) (last := 384)
    (c := [1, 2, 4, 8, 16, 32, 48, 96, 192, 384]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_48_96_192_384_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384] ++ [385] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 385] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384] ++ [386] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 386] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384] ++ [388] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 388] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384] ++ [392] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 392] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384] ++ [400] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 400] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384] ++ [416] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 416] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384] ++ [432] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 432] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384] ++ [480] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 480] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384] ++ [576] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 576] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192, 384] ++ [768] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384, 768] by rfl,
    N_1_2_4_8_16_32_48_96_192_384_385, N_1_2_4_8_16_32_48_96_192_384_386, N_1_2_4_8_16_32_48_96_192_384_388, N_1_2_4_8_16_32_48_96_192_384_392, N_1_2_4_8_16_32_48_96_192_384_400, N_1_2_4_8_16_32_48_96_192_384_416, N_1_2_4_8_16_32_48_96_192_384_432, N_1_2_4_8_16_32_48_96_192_384_480, N_1_2_4_8_16_32_48_96_192_384_576, N_1_2_4_8_16_32_48_96_192_384_768]
  rfl

private theorem N_1_2_4_8_16_32_48_96_192_candidates :
    candidates 11034 6 192 [1, 2, 4, 8, 16, 32, 48, 96, 192] = [193, 194, 196, 200, 208, 224, 240, 288, 384] := by decide
theorem N_1_2_4_8_16_32_48_96_192 : search 11034 7 [1, 2, 4, 8, 16, 32, 48, 96, 192] = false := by
  rw [search_step (target := 11034) (r := 6) (last := 192)
    (c := [1, 2, 4, 8, 16, 32, 48, 96, 192]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_48_96_192_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 48, 96, 192] ++ [193] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 193] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192] ++ [194] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 194] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192] ++ [196] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 196] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192] ++ [200] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 200] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192] ++ [208] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 208] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192] ++ [224] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 224] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192] ++ [240] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 240] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192] ++ [288] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 288] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96, 192] ++ [384] = [1, 2, 4, 8, 16, 32, 48, 96, 192, 384] by rfl,
    N_1_2_4_8_16_32_48_96_192_193, N_1_2_4_8_16_32_48_96_192_194, N_1_2_4_8_16_32_48_96_192_196, N_1_2_4_8_16_32_48_96_192_200, N_1_2_4_8_16_32_48_96_192_208, N_1_2_4_8_16_32_48_96_192_224, N_1_2_4_8_16_32_48_96_192_240, N_1_2_4_8_16_32_48_96_192_288, N_1_2_4_8_16_32_48_96_192_384]
  rfl

private theorem N_1_2_4_8_16_32_48_96_candidates :
    candidates 11034 7 96 [1, 2, 4, 8, 16, 32, 48, 96] = [97, 98, 100, 104, 112, 128, 144, 192] := by decide
theorem N_1_2_4_8_16_32_48_96 : search 11034 8 [1, 2, 4, 8, 16, 32, 48, 96] = false := by
  rw [search_step (target := 11034) (r := 7) (last := 96)
    (c := [1, 2, 4, 8, 16, 32, 48, 96]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_48_96_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 48, 96] ++ [97] = [1, 2, 4, 8, 16, 32, 48, 96, 97] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96] ++ [98] = [1, 2, 4, 8, 16, 32, 48, 96, 98] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96] ++ [100] = [1, 2, 4, 8, 16, 32, 48, 96, 100] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96] ++ [104] = [1, 2, 4, 8, 16, 32, 48, 96, 104] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96] ++ [112] = [1, 2, 4, 8, 16, 32, 48, 96, 112] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96] ++ [128] = [1, 2, 4, 8, 16, 32, 48, 96, 128] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96] ++ [144] = [1, 2, 4, 8, 16, 32, 48, 96, 144] by rfl,
    show [1, 2, 4, 8, 16, 32, 48, 96] ++ [192] = [1, 2, 4, 8, 16, 32, 48, 96, 192] by rfl,
    N_1_2_4_8_16_32_48_96_97, N_1_2_4_8_16_32_48_96_98, N_1_2_4_8_16_32_48_96_100, N_1_2_4_8_16_32_48_96_104, N_1_2_4_8_16_32_48_96_112, N_1_2_4_8_16_32_48_96_128, N_1_2_4_8_16_32_48_96_144, N_1_2_4_8_16_32_48_96_192]
  rfl

private theorem N_1_2_4_8_16_32_48_candidates :
    candidates 11034 8 48 [1, 2, 4, 8, 16, 32, 48] = [49, 50, 52, 56, 64, 80, 96] := by decide
theorem N_1_2_4_8_16_32_48 : search 11034 9 [1, 2, 4, 8, 16, 32, 48] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 48)
    (c := [1, 2, 4, 8, 16, 32, 48]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_48_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 48] ++ [49] = [1, 2, 4, 8, 16, 32, 48, 49] by rfl,
    show [1, 2, 4, 8, 16, 32, 48] ++ [50] = [1, 2, 4, 8, 16, 32, 48, 50] by rfl,
    show [1, 2, 4, 8, 16, 32, 48] ++ [52] = [1, 2, 4, 8, 16, 32, 48, 52] by rfl,
    show [1, 2, 4, 8, 16, 32, 48] ++ [56] = [1, 2, 4, 8, 16, 32, 48, 56] by rfl,
    show [1, 2, 4, 8, 16, 32, 48] ++ [64] = [1, 2, 4, 8, 16, 32, 48, 64] by rfl,
    show [1, 2, 4, 8, 16, 32, 48] ++ [80] = [1, 2, 4, 8, 16, 32, 48, 80] by rfl,
    show [1, 2, 4, 8, 16, 32, 48] ++ [96] = [1, 2, 4, 8, 16, 32, 48, 96] by rfl,
    N_1_2_4_8_16_32_48_49, N_1_2_4_8_16_32_48_50, N_1_2_4_8_16_32_48_52, N_1_2_4_8_16_32_48_56, N_1_2_4_8_16_32_48_64, N_1_2_4_8_16_32_48_80, N_1_2_4_8_16_32_48_96]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_65 : search 11034 8 [1, 2, 4, 8, 16, 32, 64, 65] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_66 : search 11034 8 [1, 2, 4, 8, 16, 32, 64, 66] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_68 : search 11034 8 [1, 2, 4, 8, 16, 32, 64, 68] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_72 : search 11034 8 [1, 2, 4, 8, 16, 32, 64, 72] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_80_88 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 80, 88] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_80_96 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 80, 96] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_80_112 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 80, 112] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_80_128 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 80, 128] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_80_144 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 80, 144] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_80_160 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 80, 160] = false := by decide +kernel

private theorem N_1_2_4_8_16_32_64_80_candidates :
    candidates 11034 7 80 [1, 2, 4, 8, 16, 32, 64, 80] = [128, 88, 96, 112, 144, 160] := by decide
theorem N_1_2_4_8_16_32_64_80 : search 11034 8 [1, 2, 4, 8, 16, 32, 64, 80] = false := by
  rw [search_step (target := 11034) (r := 7) (last := 80)
    (c := [1, 2, 4, 8, 16, 32, 64, 80]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_80_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 80] ++ [128] = [1, 2, 4, 8, 16, 32, 64, 80, 128] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 80] ++ [88] = [1, 2, 4, 8, 16, 32, 64, 80, 88] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 80] ++ [96] = [1, 2, 4, 8, 16, 32, 64, 80, 96] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 80] ++ [112] = [1, 2, 4, 8, 16, 32, 64, 80, 112] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 80] ++ [144] = [1, 2, 4, 8, 16, 32, 64, 80, 144] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 80] ++ [160] = [1, 2, 4, 8, 16, 32, 64, 80, 160] by rfl,
    N_1_2_4_8_16_32_64_80_128, N_1_2_4_8_16_32_64_80_88, N_1_2_4_8_16_32_64_80_96, N_1_2_4_8_16_32_64_80_112, N_1_2_4_8_16_32_64_80_144, N_1_2_4_8_16_32_64_80_160]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_97 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 96, 97] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_98 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 96, 98] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_100 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 96, 100] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_104 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 96, 104] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_112 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 96, 112] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_128 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 96, 128] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_160 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 96, 160] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_193 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 96, 192, 193] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_194 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 96, 192, 194] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_196 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 96, 192, 196] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_200 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 96, 192, 200] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_208 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 96, 192, 208] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_224 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 96, 192, 224] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_256 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 96, 192, 256] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_288 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 96, 192, 288] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_385 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 385] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_386 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 386] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_388 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 388] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_392 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 392] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_400 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 400] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_416 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 416] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_448 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 448] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_480 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 480] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_576 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 576] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_769 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 769] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_770 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 770] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_772 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 772] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_776 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 776] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_784 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 784] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_800 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 800] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_832 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 832] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_864 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 864] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_960 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 960] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_1152 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1152] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_1536_1537 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1537] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_1536_1538 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1538] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_1536_1540 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1540] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_1536_1544 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1544] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_1536_1552 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1552] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_1536_1568 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1568] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_1536_1600 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1600] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_1536_1632 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1632] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_1536_1728 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1728] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_1536_1920 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1920] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_1536_2304 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 2304] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_96_192_384_768_1536_3072 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 3072] = false := by decide +kernel

open ScholzTreeLower

private theorem N_1_2_4_8_16_32_64_96_192_384_768_1536_candidates :
    candidates 11034 3 1536 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] = [1537, 1538, 1540, 1544, 1552, 1568, 1600, 1632, 1728, 1920, 2304, 3072] := by decide
theorem N_1_2_4_8_16_32_64_96_192_384_768_1536 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] = false := by
  rw [search_step (target := 11034) (r := 3) (last := 1536)
    (c := [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_96_192_384_768_1536_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] ++ [1537] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1537] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] ++ [1538] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1538] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] ++ [1540] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1540] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] ++ [1544] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1544] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] ++ [1552] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1552] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] ++ [1568] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1568] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] ++ [1600] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1600] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] ++ [1632] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1632] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] ++ [1728] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1728] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] ++ [1920] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 1920] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] ++ [2304] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 2304] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] ++ [3072] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536, 3072] by rfl,
    N_1_2_4_8_16_32_64_96_192_384_768_1536_1537, N_1_2_4_8_16_32_64_96_192_384_768_1536_1538, N_1_2_4_8_16_32_64_96_192_384_768_1536_1540, N_1_2_4_8_16_32_64_96_192_384_768_1536_1544, N_1_2_4_8_16_32_64_96_192_384_768_1536_1552, N_1_2_4_8_16_32_64_96_192_384_768_1536_1568, N_1_2_4_8_16_32_64_96_192_384_768_1536_1600, N_1_2_4_8_16_32_64_96_192_384_768_1536_1632, N_1_2_4_8_16_32_64_96_192_384_768_1536_1728, N_1_2_4_8_16_32_64_96_192_384_768_1536_1920, N_1_2_4_8_16_32_64_96_192_384_768_1536_2304, N_1_2_4_8_16_32_64_96_192_384_768_1536_3072]
  rfl

private theorem N_1_2_4_8_16_32_64_96_192_384_768_candidates :
    candidates 11034 4 768 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768] = [769, 770, 772, 776, 784, 800, 832, 864, 960, 1152, 1536] := by decide
theorem N_1_2_4_8_16_32_64_96_192_384_768 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768] = false := by
  rw [search_step (target := 11034) (r := 4) (last := 768)
    (c := [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_96_192_384_768_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768] ++ [769] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 769] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768] ++ [770] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 770] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768] ++ [772] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 772] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768] ++ [776] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 776] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768] ++ [784] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 784] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768] ++ [800] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 800] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768] ++ [832] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 832] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768] ++ [864] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 864] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768] ++ [960] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 960] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768] ++ [1152] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1152] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768] ++ [1536] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768, 1536] by rfl,
    N_1_2_4_8_16_32_64_96_192_384_768_769, N_1_2_4_8_16_32_64_96_192_384_768_770, N_1_2_4_8_16_32_64_96_192_384_768_772, N_1_2_4_8_16_32_64_96_192_384_768_776, N_1_2_4_8_16_32_64_96_192_384_768_784, N_1_2_4_8_16_32_64_96_192_384_768_800, N_1_2_4_8_16_32_64_96_192_384_768_832, N_1_2_4_8_16_32_64_96_192_384_768_864, N_1_2_4_8_16_32_64_96_192_384_768_960, N_1_2_4_8_16_32_64_96_192_384_768_1152, N_1_2_4_8_16_32_64_96_192_384_768_1536]
  rfl

private theorem N_1_2_4_8_16_32_64_96_192_384_candidates :
    candidates 11034 5 384 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384] = [385, 386, 388, 392, 400, 416, 448, 480, 576, 768] := by decide
theorem N_1_2_4_8_16_32_64_96_192_384 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 96, 192, 384] = false := by
  rw [search_step (target := 11034) (r := 5) (last := 384)
    (c := [1, 2, 4, 8, 16, 32, 64, 96, 192, 384]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_96_192_384_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384] ++ [385] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 385] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384] ++ [386] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 386] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384] ++ [388] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 388] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384] ++ [392] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 392] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384] ++ [400] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 400] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384] ++ [416] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 416] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384] ++ [448] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 448] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384] ++ [480] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 480] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384] ++ [576] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 576] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192, 384] ++ [768] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384, 768] by rfl,
    N_1_2_4_8_16_32_64_96_192_384_385, N_1_2_4_8_16_32_64_96_192_384_386, N_1_2_4_8_16_32_64_96_192_384_388, N_1_2_4_8_16_32_64_96_192_384_392, N_1_2_4_8_16_32_64_96_192_384_400, N_1_2_4_8_16_32_64_96_192_384_416, N_1_2_4_8_16_32_64_96_192_384_448, N_1_2_4_8_16_32_64_96_192_384_480, N_1_2_4_8_16_32_64_96_192_384_576, N_1_2_4_8_16_32_64_96_192_384_768]
  rfl

private theorem N_1_2_4_8_16_32_64_96_192_candidates :
    candidates 11034 6 192 [1, 2, 4, 8, 16, 32, 64, 96, 192] = [193, 194, 196, 200, 208, 224, 256, 288, 384] := by decide
theorem N_1_2_4_8_16_32_64_96_192 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 96, 192] = false := by
  rw [search_step (target := 11034) (r := 6) (last := 192)
    (c := [1, 2, 4, 8, 16, 32, 64, 96, 192]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_96_192_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 96, 192] ++ [193] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 193] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192] ++ [194] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 194] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192] ++ [196] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 196] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192] ++ [200] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 200] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192] ++ [208] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 208] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192] ++ [224] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 224] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192] ++ [256] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 256] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192] ++ [288] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 288] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96, 192] ++ [384] = [1, 2, 4, 8, 16, 32, 64, 96, 192, 384] by rfl,
    N_1_2_4_8_16_32_64_96_192_193, N_1_2_4_8_16_32_64_96_192_194, N_1_2_4_8_16_32_64_96_192_196, N_1_2_4_8_16_32_64_96_192_200, N_1_2_4_8_16_32_64_96_192_208, N_1_2_4_8_16_32_64_96_192_224, N_1_2_4_8_16_32_64_96_192_256, N_1_2_4_8_16_32_64_96_192_288, N_1_2_4_8_16_32_64_96_192_384]
  rfl

private theorem N_1_2_4_8_16_32_64_96_candidates :
    candidates 11034 7 96 [1, 2, 4, 8, 16, 32, 64, 96] = [97, 98, 100, 104, 112, 128, 160, 192] := by decide
theorem N_1_2_4_8_16_32_64_96 : search 11034 8 [1, 2, 4, 8, 16, 32, 64, 96] = false := by
  rw [search_step (target := 11034) (r := 7) (last := 96)
    (c := [1, 2, 4, 8, 16, 32, 64, 96]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_96_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 96] ++ [97] = [1, 2, 4, 8, 16, 32, 64, 96, 97] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96] ++ [98] = [1, 2, 4, 8, 16, 32, 64, 96, 98] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96] ++ [100] = [1, 2, 4, 8, 16, 32, 64, 96, 100] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96] ++ [104] = [1, 2, 4, 8, 16, 32, 64, 96, 104] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96] ++ [112] = [1, 2, 4, 8, 16, 32, 64, 96, 112] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96] ++ [128] = [1, 2, 4, 8, 16, 32, 64, 96, 128] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96] ++ [160] = [1, 2, 4, 8, 16, 32, 64, 96, 160] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 96] ++ [192] = [1, 2, 4, 8, 16, 32, 64, 96, 192] by rfl,
    N_1_2_4_8_16_32_64_96_97, N_1_2_4_8_16_32_64_96_98, N_1_2_4_8_16_32_64_96_100, N_1_2_4_8_16_32_64_96_104, N_1_2_4_8_16_32_64_96_112, N_1_2_4_8_16_32_64_96_128, N_1_2_4_8_16_32_64_96_160, N_1_2_4_8_16_32_64_96_192]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_129 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 128, 129] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_130 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 128, 130] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_132 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 128, 132] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_136 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 128, 136] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_144 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 128, 144] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_160_176 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 160, 176] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_160_192 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 160, 192] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_160_224 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 160, 224] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_160_256 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 160, 256] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_160_288 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 160, 288] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_160_320 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 160, 320] = false := by decide +kernel

private theorem N_1_2_4_8_16_32_64_128_160_candidates :
    candidates 11034 6 160 [1, 2, 4, 8, 16, 32, 64, 128, 160] = [256, 176, 192, 224, 288, 320] := by decide
theorem N_1_2_4_8_16_32_64_128_160 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 128, 160] = false := by
  rw [search_step (target := 11034) (r := 6) (last := 160)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 160]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_160_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 160] ++ [256] = [1, 2, 4, 8, 16, 32, 64, 128, 160, 256] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 160] ++ [176] = [1, 2, 4, 8, 16, 32, 64, 128, 160, 176] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 160] ++ [192] = [1, 2, 4, 8, 16, 32, 64, 128, 160, 192] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 160] ++ [224] = [1, 2, 4, 8, 16, 32, 64, 128, 160, 224] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 160] ++ [288] = [1, 2, 4, 8, 16, 32, 64, 128, 160, 288] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 160] ++ [320] = [1, 2, 4, 8, 16, 32, 64, 128, 160, 320] by rfl,
    N_1_2_4_8_16_32_64_128_160_256, N_1_2_4_8_16_32_64_128_160_176, N_1_2_4_8_16_32_64_128_160_192, N_1_2_4_8_16_32_64_128_160_224, N_1_2_4_8_16_32_64_128_160_288, N_1_2_4_8_16_32_64_128_160_320]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_193 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 192, 193] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_194 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 192, 194] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_196 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 192, 196] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_200 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 192, 200] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_208 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 192, 208] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_224 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 192, 224] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_256 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 192, 256] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_320 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 192, 320] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_385 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 385] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_386 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 386] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_388 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 388] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_392 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 392] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_400 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 400] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_416 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 416] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_448 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 448] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_512 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 512] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_576 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 576] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_769 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 769] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_770 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 770] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_772 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 772] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_776 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 776] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_784 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 784] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_800 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 800] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_832 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 832] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_896 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 896] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_960 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 960] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_1152 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1152] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_1536_1537 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1537] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_1536_1538 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1538] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_1536_1540 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1540] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_1536_1544 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1544] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_1536_1552 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1552] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_1536_1568 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1568] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_1536_1600 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1600] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_1536_1664 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1664] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_1536_1728 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1728] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_1536_1920 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1920] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_1536_2304 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 2304] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_192_384_768_1536_3072 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 3072] = false := by decide +kernel

private theorem N_1_2_4_8_16_32_64_128_192_384_768_1536_candidates :
    candidates 11034 3 1536 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] = [1537, 1538, 1540, 1544, 1552, 1568, 1600, 1664, 1728, 1920, 2304, 3072] := by decide
theorem N_1_2_4_8_16_32_64_128_192_384_768_1536 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] = false := by
  rw [search_step (target := 11034) (r := 3) (last := 1536)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_192_384_768_1536_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] ++ [1537] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1537] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] ++ [1538] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1538] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] ++ [1540] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1540] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] ++ [1544] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1544] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] ++ [1552] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1552] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] ++ [1568] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1568] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] ++ [1600] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1600] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] ++ [1664] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1664] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] ++ [1728] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1728] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] ++ [1920] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 1920] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] ++ [2304] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 2304] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] ++ [3072] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536, 3072] by rfl,
    N_1_2_4_8_16_32_64_128_192_384_768_1536_1537, N_1_2_4_8_16_32_64_128_192_384_768_1536_1538, N_1_2_4_8_16_32_64_128_192_384_768_1536_1540, N_1_2_4_8_16_32_64_128_192_384_768_1536_1544, N_1_2_4_8_16_32_64_128_192_384_768_1536_1552, N_1_2_4_8_16_32_64_128_192_384_768_1536_1568, N_1_2_4_8_16_32_64_128_192_384_768_1536_1600, N_1_2_4_8_16_32_64_128_192_384_768_1536_1664, N_1_2_4_8_16_32_64_128_192_384_768_1536_1728, N_1_2_4_8_16_32_64_128_192_384_768_1536_1920, N_1_2_4_8_16_32_64_128_192_384_768_1536_2304, N_1_2_4_8_16_32_64_128_192_384_768_1536_3072]
  rfl

private theorem N_1_2_4_8_16_32_64_128_192_384_768_candidates :
    candidates 11034 4 768 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768] = [769, 770, 772, 776, 784, 800, 832, 896, 960, 1152, 1536] := by decide
theorem N_1_2_4_8_16_32_64_128_192_384_768 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768] = false := by
  rw [search_step (target := 11034) (r := 4) (last := 768)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_192_384_768_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768] ++ [769] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 769] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768] ++ [770] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 770] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768] ++ [772] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 772] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768] ++ [776] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 776] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768] ++ [784] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 784] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768] ++ [800] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 800] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768] ++ [832] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 832] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768] ++ [896] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 896] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768] ++ [960] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 960] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768] ++ [1152] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1152] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768] ++ [1536] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768, 1536] by rfl,
    N_1_2_4_8_16_32_64_128_192_384_768_769, N_1_2_4_8_16_32_64_128_192_384_768_770, N_1_2_4_8_16_32_64_128_192_384_768_772, N_1_2_4_8_16_32_64_128_192_384_768_776, N_1_2_4_8_16_32_64_128_192_384_768_784, N_1_2_4_8_16_32_64_128_192_384_768_800, N_1_2_4_8_16_32_64_128_192_384_768_832, N_1_2_4_8_16_32_64_128_192_384_768_896, N_1_2_4_8_16_32_64_128_192_384_768_960, N_1_2_4_8_16_32_64_128_192_384_768_1152, N_1_2_4_8_16_32_64_128_192_384_768_1536]
  rfl

private theorem N_1_2_4_8_16_32_64_128_192_384_candidates :
    candidates 11034 5 384 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384] = [385, 386, 388, 392, 400, 416, 448, 512, 576, 768] := by decide
theorem N_1_2_4_8_16_32_64_128_192_384 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 192, 384] = false := by
  rw [search_step (target := 11034) (r := 5) (last := 384)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 192, 384]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_192_384_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384] ++ [385] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 385] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384] ++ [386] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 386] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384] ++ [388] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 388] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384] ++ [392] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 392] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384] ++ [400] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 400] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384] ++ [416] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 416] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384] ++ [448] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 448] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384] ++ [512] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 512] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384] ++ [576] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 576] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192, 384] ++ [768] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384, 768] by rfl,
    N_1_2_4_8_16_32_64_128_192_384_385, N_1_2_4_8_16_32_64_128_192_384_386, N_1_2_4_8_16_32_64_128_192_384_388, N_1_2_4_8_16_32_64_128_192_384_392, N_1_2_4_8_16_32_64_128_192_384_400, N_1_2_4_8_16_32_64_128_192_384_416, N_1_2_4_8_16_32_64_128_192_384_448, N_1_2_4_8_16_32_64_128_192_384_512, N_1_2_4_8_16_32_64_128_192_384_576, N_1_2_4_8_16_32_64_128_192_384_768]
  rfl

private theorem N_1_2_4_8_16_32_64_128_192_candidates :
    candidates 11034 6 192 [1, 2, 4, 8, 16, 32, 64, 128, 192] = [193, 194, 196, 200, 208, 224, 256, 320, 384] := by decide
theorem N_1_2_4_8_16_32_64_128_192 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 128, 192] = false := by
  rw [search_step (target := 11034) (r := 6) (last := 192)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 192]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_192_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 192] ++ [193] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 193] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192] ++ [194] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 194] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192] ++ [196] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 196] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192] ++ [200] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 200] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192] ++ [208] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 208] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192] ++ [224] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 224] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192] ++ [256] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 256] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192] ++ [320] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 320] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 192] ++ [384] = [1, 2, 4, 8, 16, 32, 64, 128, 192, 384] by rfl,
    N_1_2_4_8_16_32_64_128_192_193, N_1_2_4_8_16_32_64_128_192_194, N_1_2_4_8_16_32_64_128_192_196, N_1_2_4_8_16_32_64_128_192_200, N_1_2_4_8_16_32_64_128_192_208, N_1_2_4_8_16_32_64_128_192_224, N_1_2_4_8_16_32_64_128_192_256, N_1_2_4_8_16_32_64_128_192_320, N_1_2_4_8_16_32_64_128_192_384]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_257 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 256, 257] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_258 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 256, 258] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_260 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 256, 260] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_264 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 256, 264] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_272 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 256, 272] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_288 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 256, 288] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_320 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 256, 320] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_385 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 385] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_386 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 386] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_388 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 388] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_392 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 392] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_400 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 400] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_416 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 416] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_448 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 448] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_512 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 512] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_640 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 640] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_769 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 769] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_770 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 770] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_772 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 772] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_776 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 776] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_784 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 784] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_800 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 800] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_832 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 832] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_896 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 896] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_1024 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1024] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_1152 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1152] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_1536_1537 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1537] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_1536_1538 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1538] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_1536_1540 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1540] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_1536_1544 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1544] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_1536_1552 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1552] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_1536_1568 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1568] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_1536_1600 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1600] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_1536_1664 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1664] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_1536_1792 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1792] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_1536_1920 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1920] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_1536_2304 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 2304] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_384_768_1536_3072 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 3072] = false := by decide +kernel

private theorem N_1_2_4_8_16_32_64_128_256_384_768_1536_candidates :
    candidates 11034 3 1536 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] = [1537, 1538, 1540, 1544, 1552, 1568, 1600, 1664, 1792, 1920, 2304, 3072] := by decide
theorem N_1_2_4_8_16_32_64_128_256_384_768_1536 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] = false := by
  rw [search_step (target := 11034) (r := 3) (last := 1536)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_256_384_768_1536_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] ++ [1537] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1537] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] ++ [1538] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1538] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] ++ [1540] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1540] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] ++ [1544] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1544] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] ++ [1552] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1552] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] ++ [1568] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1568] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] ++ [1600] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1600] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] ++ [1664] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1664] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] ++ [1792] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1792] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] ++ [1920] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 1920] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] ++ [2304] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 2304] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] ++ [3072] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536, 3072] by rfl,
    N_1_2_4_8_16_32_64_128_256_384_768_1536_1537, N_1_2_4_8_16_32_64_128_256_384_768_1536_1538, N_1_2_4_8_16_32_64_128_256_384_768_1536_1540, N_1_2_4_8_16_32_64_128_256_384_768_1536_1544, N_1_2_4_8_16_32_64_128_256_384_768_1536_1552, N_1_2_4_8_16_32_64_128_256_384_768_1536_1568, N_1_2_4_8_16_32_64_128_256_384_768_1536_1600, N_1_2_4_8_16_32_64_128_256_384_768_1536_1664, N_1_2_4_8_16_32_64_128_256_384_768_1536_1792, N_1_2_4_8_16_32_64_128_256_384_768_1536_1920, N_1_2_4_8_16_32_64_128_256_384_768_1536_2304, N_1_2_4_8_16_32_64_128_256_384_768_1536_3072]
  rfl

private theorem N_1_2_4_8_16_32_64_128_256_384_768_candidates :
    candidates 11034 4 768 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768] = [769, 770, 772, 776, 784, 800, 832, 896, 1024, 1152, 1536] := by decide
theorem N_1_2_4_8_16_32_64_128_256_384_768 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768] = false := by
  rw [search_step (target := 11034) (r := 4) (last := 768)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_256_384_768_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768] ++ [769] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 769] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768] ++ [770] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 770] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768] ++ [772] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 772] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768] ++ [776] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 776] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768] ++ [784] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 784] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768] ++ [800] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 800] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768] ++ [832] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 832] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768] ++ [896] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 896] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768] ++ [1024] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1024] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768] ++ [1152] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1152] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768] ++ [1536] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768, 1536] by rfl,
    N_1_2_4_8_16_32_64_128_256_384_768_769, N_1_2_4_8_16_32_64_128_256_384_768_770, N_1_2_4_8_16_32_64_128_256_384_768_772, N_1_2_4_8_16_32_64_128_256_384_768_776, N_1_2_4_8_16_32_64_128_256_384_768_784, N_1_2_4_8_16_32_64_128_256_384_768_800, N_1_2_4_8_16_32_64_128_256_384_768_832, N_1_2_4_8_16_32_64_128_256_384_768_896, N_1_2_4_8_16_32_64_128_256_384_768_1024, N_1_2_4_8_16_32_64_128_256_384_768_1152, N_1_2_4_8_16_32_64_128_256_384_768_1536]
  rfl

open ScholzTreeLower

private theorem N_1_2_4_8_16_32_64_128_256_384_candidates :
    candidates 11034 5 384 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384] = [385, 386, 388, 392, 400, 416, 448, 512, 640, 768] := by decide
theorem N_1_2_4_8_16_32_64_128_256_384 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 256, 384] = false := by
  rw [search_step (target := 11034) (r := 5) (last := 384)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 256, 384]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_256_384_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384] ++ [385] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 385] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384] ++ [386] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 386] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384] ++ [388] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 388] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384] ++ [392] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 392] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384] ++ [400] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 400] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384] ++ [416] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 416] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384] ++ [448] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 448] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384] ++ [512] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 512] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384] ++ [640] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 640] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 384] ++ [768] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384, 768] by rfl,
    N_1_2_4_8_16_32_64_128_256_384_385, N_1_2_4_8_16_32_64_128_256_384_386, N_1_2_4_8_16_32_64_128_256_384_388, N_1_2_4_8_16_32_64_128_256_384_392, N_1_2_4_8_16_32_64_128_256_384_400, N_1_2_4_8_16_32_64_128_256_384_416, N_1_2_4_8_16_32_64_128_256_384_448, N_1_2_4_8_16_32_64_128_256_384_512, N_1_2_4_8_16_32_64_128_256_384_640, N_1_2_4_8_16_32_64_128_256_384_768]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_513 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 513] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_514 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 514] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_516 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 516] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_520 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 520] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_528 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 528] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_544 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 544] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_576 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 576] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_640 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 640] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_769 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 769] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_770 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 770] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_772 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 772] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_776 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 776] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_784 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 784] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_800 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 800] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_832 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 832] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_896 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 896] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_1024 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1024] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_1280 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1280] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_1536_1537 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1537] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_1536_1538 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1538] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_1536_1540 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1540] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_1536_1544 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1544] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_1536_1552 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1552] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_1536_1568 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1568] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_1536_1600 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1600] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_1536_1664 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1664] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_1536_1792 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1792] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_1536_2048 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 2048] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_1536_2304 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 2304] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_768_1536_3072 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 3072] = false := by decide +kernel

private theorem N_1_2_4_8_16_32_64_128_256_512_768_1536_candidates :
    candidates 11034 3 1536 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] = [1537, 1538, 1540, 1544, 1552, 1568, 1600, 1664, 1792, 2048, 2304, 3072] := by decide
theorem N_1_2_4_8_16_32_64_128_256_512_768_1536 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] = false := by
  rw [search_step (target := 11034) (r := 3) (last := 1536)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_256_512_768_1536_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] ++ [1537] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1537] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] ++ [1538] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1538] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] ++ [1540] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1540] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] ++ [1544] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1544] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] ++ [1552] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1552] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] ++ [1568] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1568] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] ++ [1600] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1600] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] ++ [1664] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1664] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] ++ [1792] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 1792] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] ++ [2048] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 2048] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] ++ [2304] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 2304] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] ++ [3072] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536, 3072] by rfl,
    N_1_2_4_8_16_32_64_128_256_512_768_1536_1537, N_1_2_4_8_16_32_64_128_256_512_768_1536_1538, N_1_2_4_8_16_32_64_128_256_512_768_1536_1540, N_1_2_4_8_16_32_64_128_256_512_768_1536_1544, N_1_2_4_8_16_32_64_128_256_512_768_1536_1552, N_1_2_4_8_16_32_64_128_256_512_768_1536_1568, N_1_2_4_8_16_32_64_128_256_512_768_1536_1600, N_1_2_4_8_16_32_64_128_256_512_768_1536_1664, N_1_2_4_8_16_32_64_128_256_512_768_1536_1792, N_1_2_4_8_16_32_64_128_256_512_768_1536_2048, N_1_2_4_8_16_32_64_128_256_512_768_1536_2304, N_1_2_4_8_16_32_64_128_256_512_768_1536_3072]
  rfl

private theorem N_1_2_4_8_16_32_64_128_256_512_768_candidates :
    candidates 11034 4 768 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768] = [769, 770, 772, 776, 784, 800, 832, 896, 1024, 1280, 1536] := by decide
theorem N_1_2_4_8_16_32_64_128_256_512_768 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768] = false := by
  rw [search_step (target := 11034) (r := 4) (last := 768)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_256_512_768_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768] ++ [769] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 769] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768] ++ [770] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 770] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768] ++ [772] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 772] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768] ++ [776] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 776] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768] ++ [784] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 784] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768] ++ [800] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 800] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768] ++ [832] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 832] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768] ++ [896] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 896] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768] ++ [1024] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1024] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768] ++ [1280] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1280] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768] ++ [1536] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768, 1536] by rfl,
    N_1_2_4_8_16_32_64_128_256_512_768_769, N_1_2_4_8_16_32_64_128_256_512_768_770, N_1_2_4_8_16_32_64_128_256_512_768_772, N_1_2_4_8_16_32_64_128_256_512_768_776, N_1_2_4_8_16_32_64_128_256_512_768_784, N_1_2_4_8_16_32_64_128_256_512_768_800, N_1_2_4_8_16_32_64_128_256_512_768_832, N_1_2_4_8_16_32_64_128_256_512_768_896, N_1_2_4_8_16_32_64_128_256_512_768_1024, N_1_2_4_8_16_32_64_128_256_512_768_1280, N_1_2_4_8_16_32_64_128_256_512_768_1536]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1025 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1025] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1026 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1026] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1028 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1028] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1032 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1032] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1040 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1040] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1056 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1056] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1088 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1088] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1152 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1152] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1280 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1280] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1536_1537 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1537] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1536_1538 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1538] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1536_1540 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1540] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1536_1544 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1544] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1536_1552 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1552] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1536_1568 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1568] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1536_1600 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1600] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1536_1664 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1664] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1536_1792 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1792] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1536_2048 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 2048] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1536_2560 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 2560] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1536_3072 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 3072] = false := by decide +kernel

private theorem N_1_2_4_8_16_32_64_128_256_512_1024_1536_candidates :
    candidates 11034 3 1536 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] = [1537, 1538, 1540, 1544, 1552, 1568, 1600, 1664, 1792, 2048, 2560, 3072] := by decide
theorem N_1_2_4_8_16_32_64_128_256_512_1024_1536 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] = false := by
  rw [search_step (target := 11034) (r := 3) (last := 1536)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_256_512_1024_1536_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] ++ [1537] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1537] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] ++ [1538] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1538] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] ++ [1540] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1540] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] ++ [1544] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1544] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] ++ [1552] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1552] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] ++ [1568] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1568] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] ++ [1600] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1600] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] ++ [1664] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1664] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] ++ [1792] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 1792] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] ++ [2048] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 2048] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] ++ [2560] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 2560] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] ++ [3072] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 3072] by rfl,
    N_1_2_4_8_16_32_64_128_256_512_1024_1536_1537, N_1_2_4_8_16_32_64_128_256_512_1024_1536_1538, N_1_2_4_8_16_32_64_128_256_512_1024_1536_1540, N_1_2_4_8_16_32_64_128_256_512_1024_1536_1544, N_1_2_4_8_16_32_64_128_256_512_1024_1536_1552, N_1_2_4_8_16_32_64_128_256_512_1024_1536_1568, N_1_2_4_8_16_32_64_128_256_512_1024_1536_1600, N_1_2_4_8_16_32_64_128_256_512_1024_1536_1664, N_1_2_4_8_16_32_64_128_256_512_1024_1536_1792, N_1_2_4_8_16_32_64_128_256_512_1024_1536_2048, N_1_2_4_8_16_32_64_128_256_512_1024_1536_2560, N_1_2_4_8_16_32_64_128_256_512_1024_1536_3072]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_2049 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2049] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_2050 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2050] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_2052 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2052] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_2056 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2056] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_2064 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2064] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_2080 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2080] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_2112 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2112] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_2176 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2176] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_2304 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2304] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_2560 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2560] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_3072 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 3072] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4097 : search 11034 2 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4097] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4098 : search 11034 2 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4098] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4100 : search 11034 2 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4100] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4104 : search 11034 2 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4104] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4112 : search 11034 2 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4112] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4128 : search 11034 2 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4128] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4160 : search 11034 2 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4160] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4224 : search 11034 2 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4224] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4352 : search 11034 2 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4352] = false := by decide +kernel

open ScholzTreeLower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4608 : search 11034 2 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4608] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_5120 : search 11034 2 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 5120] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_6144 : search 11034 2 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 6144] = false := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_8192 : search 11034 2 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192] = false := by decide +kernel

private theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_candidates :
    candidates 11034 2 4096 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] = [4097, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6144, 8192] := by decide
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096 : search 11034 3 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] = false := by
  rw [search_step (target := 11034) (r := 2) (last := 4096)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] ++ [4097] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4097] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] ++ [4098] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4098] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] ++ [4100] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4100] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] ++ [4104] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4104] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] ++ [4112] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4112] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] ++ [4128] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4128] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] ++ [4160] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4160] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] ++ [4224] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4224] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] ++ [4352] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4352] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] ++ [4608] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 4608] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] ++ [5120] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 5120] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] ++ [6144] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 6144] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] ++ [8192] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192] by rfl,
    N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4097, N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4098, N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4100, N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4104, N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4112, N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4128, N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4160, N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4224, N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4352, N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_4608, N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_5120, N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_6144, N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096_8192]
  rfl

private theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048_candidates :
    candidates 11034 3 2048 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] = [2049, 2050, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3072, 4096] := by decide
theorem N_1_2_4_8_16_32_64_128_256_512_1024_2048 : search 11034 4 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] = false := by
  rw [search_step (target := 11034) (r := 3) (last := 2048)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_256_512_1024_2048_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] ++ [2049] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2049] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] ++ [2050] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2050] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] ++ [2052] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2052] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] ++ [2056] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2056] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] ++ [2064] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2064] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] ++ [2080] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2080] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] ++ [2112] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2112] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] ++ [2176] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2176] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] ++ [2304] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2304] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] ++ [2560] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 2560] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] ++ [3072] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 3072] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] ++ [4096] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] by rfl,
    N_1_2_4_8_16_32_64_128_256_512_1024_2048_2049, N_1_2_4_8_16_32_64_128_256_512_1024_2048_2050, N_1_2_4_8_16_32_64_128_256_512_1024_2048_2052, N_1_2_4_8_16_32_64_128_256_512_1024_2048_2056, N_1_2_4_8_16_32_64_128_256_512_1024_2048_2064, N_1_2_4_8_16_32_64_128_256_512_1024_2048_2080, N_1_2_4_8_16_32_64_128_256_512_1024_2048_2112, N_1_2_4_8_16_32_64_128_256_512_1024_2048_2176, N_1_2_4_8_16_32_64_128_256_512_1024_2048_2304, N_1_2_4_8_16_32_64_128_256_512_1024_2048_2560, N_1_2_4_8_16_32_64_128_256_512_1024_2048_3072, N_1_2_4_8_16_32_64_128_256_512_1024_2048_4096]
  rfl

private theorem N_1_2_4_8_16_32_64_128_256_512_1024_candidates :
    candidates 11034 4 1024 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] = [1025, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1536, 2048] := by decide
theorem N_1_2_4_8_16_32_64_128_256_512_1024 : search 11034 5 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] = false := by
  rw [search_step (target := 11034) (r := 4) (last := 1024)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_256_512_1024_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] ++ [1025] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1025] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] ++ [1026] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1026] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] ++ [1028] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1028] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] ++ [1032] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1032] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] ++ [1040] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1040] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] ++ [1056] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1056] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] ++ [1088] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1088] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] ++ [1152] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1152] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] ++ [1280] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1280] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] ++ [1536] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] ++ [2048] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] by rfl,
    N_1_2_4_8_16_32_64_128_256_512_1024_1025, N_1_2_4_8_16_32_64_128_256_512_1024_1026, N_1_2_4_8_16_32_64_128_256_512_1024_1028, N_1_2_4_8_16_32_64_128_256_512_1024_1032, N_1_2_4_8_16_32_64_128_256_512_1024_1040, N_1_2_4_8_16_32_64_128_256_512_1024_1056, N_1_2_4_8_16_32_64_128_256_512_1024_1088, N_1_2_4_8_16_32_64_128_256_512_1024_1152, N_1_2_4_8_16_32_64_128_256_512_1024_1280, N_1_2_4_8_16_32_64_128_256_512_1024_1536, N_1_2_4_8_16_32_64_128_256_512_1024_2048]
  rfl

private theorem N_1_2_4_8_16_32_64_128_256_512_candidates :
    candidates 11034 5 512 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] = [513, 514, 516, 520, 528, 544, 576, 640, 768, 1024] := by decide
theorem N_1_2_4_8_16_32_64_128_256_512 : search 11034 6 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] = false := by
  rw [search_step (target := 11034) (r := 5) (last := 512)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_256_512_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] ++ [513] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 513] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] ++ [514] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 514] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] ++ [516] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 516] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] ++ [520] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 520] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] ++ [528] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 528] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] ++ [544] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 544] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] ++ [576] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 576] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] ++ [640] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 640] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] ++ [768] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 768] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] ++ [1024] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] by rfl,
    N_1_2_4_8_16_32_64_128_256_512_513, N_1_2_4_8_16_32_64_128_256_512_514, N_1_2_4_8_16_32_64_128_256_512_516, N_1_2_4_8_16_32_64_128_256_512_520, N_1_2_4_8_16_32_64_128_256_512_528, N_1_2_4_8_16_32_64_128_256_512_544, N_1_2_4_8_16_32_64_128_256_512_576, N_1_2_4_8_16_32_64_128_256_512_640, N_1_2_4_8_16_32_64_128_256_512_768, N_1_2_4_8_16_32_64_128_256_512_1024]
  rfl

private theorem N_1_2_4_8_16_32_64_128_256_candidates :
    candidates 11034 6 256 [1, 2, 4, 8, 16, 32, 64, 128, 256] = [257, 258, 260, 264, 272, 288, 320, 384, 512] := by decide
theorem N_1_2_4_8_16_32_64_128_256 : search 11034 7 [1, 2, 4, 8, 16, 32, 64, 128, 256] = false := by
  rw [search_step (target := 11034) (r := 6) (last := 256)
    (c := [1, 2, 4, 8, 16, 32, 64, 128, 256]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_256_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128, 256] ++ [257] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 257] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256] ++ [258] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 258] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256] ++ [260] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 260] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256] ++ [264] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 264] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256] ++ [272] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 272] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256] ++ [288] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 288] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256] ++ [320] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 320] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256] ++ [384] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 384] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128, 256] ++ [512] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] by rfl,
    N_1_2_4_8_16_32_64_128_256_257, N_1_2_4_8_16_32_64_128_256_258, N_1_2_4_8_16_32_64_128_256_260, N_1_2_4_8_16_32_64_128_256_264, N_1_2_4_8_16_32_64_128_256_272, N_1_2_4_8_16_32_64_128_256_288, N_1_2_4_8_16_32_64_128_256_320, N_1_2_4_8_16_32_64_128_256_384, N_1_2_4_8_16_32_64_128_256_512]
  rfl

private theorem N_1_2_4_8_16_32_64_128_candidates :
    candidates 11034 7 128 [1, 2, 4, 8, 16, 32, 64, 128] = [129, 130, 132, 136, 144, 160, 192, 256] := by decide
theorem N_1_2_4_8_16_32_64_128 : search 11034 8 [1, 2, 4, 8, 16, 32, 64, 128] = false := by
  rw [search_step (target := 11034) (r := 7) (last := 128)
    (c := [1, 2, 4, 8, 16, 32, 64, 128]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_128_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64, 128] ++ [129] = [1, 2, 4, 8, 16, 32, 64, 128, 129] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128] ++ [130] = [1, 2, 4, 8, 16, 32, 64, 128, 130] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128] ++ [132] = [1, 2, 4, 8, 16, 32, 64, 128, 132] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128] ++ [136] = [1, 2, 4, 8, 16, 32, 64, 128, 136] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128] ++ [144] = [1, 2, 4, 8, 16, 32, 64, 128, 144] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128] ++ [160] = [1, 2, 4, 8, 16, 32, 64, 128, 160] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128] ++ [192] = [1, 2, 4, 8, 16, 32, 64, 128, 192] by rfl,
    show [1, 2, 4, 8, 16, 32, 64, 128] ++ [256] = [1, 2, 4, 8, 16, 32, 64, 128, 256] by rfl,
    N_1_2_4_8_16_32_64_128_129, N_1_2_4_8_16_32_64_128_130, N_1_2_4_8_16_32_64_128_132, N_1_2_4_8_16_32_64_128_136, N_1_2_4_8_16_32_64_128_144, N_1_2_4_8_16_32_64_128_160, N_1_2_4_8_16_32_64_128_192, N_1_2_4_8_16_32_64_128_256]
  rfl

private theorem N_1_2_4_8_16_32_64_candidates :
    candidates 11034 8 64 [1, 2, 4, 8, 16, 32, 64] = [65, 66, 68, 72, 80, 96, 128] := by decide
theorem N_1_2_4_8_16_32_64 : search 11034 9 [1, 2, 4, 8, 16, 32, 64] = false := by
  rw [search_step (target := 11034) (r := 8) (last := 64)
    (c := [1, 2, 4, 8, 16, 32, 64]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_64_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32, 64] ++ [65] = [1, 2, 4, 8, 16, 32, 64, 65] by rfl,
    show [1, 2, 4, 8, 16, 32, 64] ++ [66] = [1, 2, 4, 8, 16, 32, 64, 66] by rfl,
    show [1, 2, 4, 8, 16, 32, 64] ++ [68] = [1, 2, 4, 8, 16, 32, 64, 68] by rfl,
    show [1, 2, 4, 8, 16, 32, 64] ++ [72] = [1, 2, 4, 8, 16, 32, 64, 72] by rfl,
    show [1, 2, 4, 8, 16, 32, 64] ++ [80] = [1, 2, 4, 8, 16, 32, 64, 80] by rfl,
    show [1, 2, 4, 8, 16, 32, 64] ++ [96] = [1, 2, 4, 8, 16, 32, 64, 96] by rfl,
    show [1, 2, 4, 8, 16, 32, 64] ++ [128] = [1, 2, 4, 8, 16, 32, 64, 128] by rfl,
    N_1_2_4_8_16_32_64_65, N_1_2_4_8_16_32_64_66, N_1_2_4_8_16_32_64_68, N_1_2_4_8_16_32_64_72, N_1_2_4_8_16_32_64_80, N_1_2_4_8_16_32_64_96, N_1_2_4_8_16_32_64_128]
  rfl

private theorem N_1_2_4_8_16_32_candidates :
    candidates 11034 9 32 [1, 2, 4, 8, 16, 32] = [33, 34, 36, 40, 48, 64] := by decide
theorem N_1_2_4_8_16_32 : search 11034 10 [1, 2, 4, 8, 16, 32] = false := by
  rw [search_step (target := 11034) (r := 9) (last := 32)
    (c := [1, 2, 4, 8, 16, 32]) (by decide) (by decide) (by decide), N_1_2_4_8_16_32_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16, 32] ++ [33] = [1, 2, 4, 8, 16, 32, 33] by rfl,
    show [1, 2, 4, 8, 16, 32] ++ [34] = [1, 2, 4, 8, 16, 32, 34] by rfl,
    show [1, 2, 4, 8, 16, 32] ++ [36] = [1, 2, 4, 8, 16, 32, 36] by rfl,
    show [1, 2, 4, 8, 16, 32] ++ [40] = [1, 2, 4, 8, 16, 32, 40] by rfl,
    show [1, 2, 4, 8, 16, 32] ++ [48] = [1, 2, 4, 8, 16, 32, 48] by rfl,
    show [1, 2, 4, 8, 16, 32] ++ [64] = [1, 2, 4, 8, 16, 32, 64] by rfl,
    N_1_2_4_8_16_32_33, N_1_2_4_8_16_32_34, N_1_2_4_8_16_32_36, N_1_2_4_8_16_32_40, N_1_2_4_8_16_32_48, N_1_2_4_8_16_32_64]
  rfl

private theorem N_1_2_4_8_16_candidates :
    candidates 11034 10 16 [1, 2, 4, 8, 16] = [17, 18, 20, 24, 32] := by decide
theorem N_1_2_4_8_16 : search 11034 11 [1, 2, 4, 8, 16] = false := by
  rw [search_step (target := 11034) (r := 10) (last := 16)
    (c := [1, 2, 4, 8, 16]) (by decide) (by decide) (by decide), N_1_2_4_8_16_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8, 16] ++ [17] = [1, 2, 4, 8, 16, 17] by rfl,
    show [1, 2, 4, 8, 16] ++ [18] = [1, 2, 4, 8, 16, 18] by rfl,
    show [1, 2, 4, 8, 16] ++ [20] = [1, 2, 4, 8, 16, 20] by rfl,
    show [1, 2, 4, 8, 16] ++ [24] = [1, 2, 4, 8, 16, 24] by rfl,
    show [1, 2, 4, 8, 16] ++ [32] = [1, 2, 4, 8, 16, 32] by rfl,
    N_1_2_4_8_16_17, N_1_2_4_8_16_18, N_1_2_4_8_16_20, N_1_2_4_8_16_24, N_1_2_4_8_16_32]
  rfl

private theorem N_1_2_4_8_candidates :
    candidates 11034 11 8 [1, 2, 4, 8] = [9, 10, 12, 16] := by decide
theorem N_1_2_4_8 : search 11034 12 [1, 2, 4, 8] = false := by
  rw [search_step (target := 11034) (r := 11) (last := 8)
    (c := [1, 2, 4, 8]) (by decide) (by decide) (by decide), N_1_2_4_8_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4, 8] ++ [9] = [1, 2, 4, 8, 9] by rfl,
    show [1, 2, 4, 8] ++ [10] = [1, 2, 4, 8, 10] by rfl,
    show [1, 2, 4, 8] ++ [12] = [1, 2, 4, 8, 12] by rfl,
    show [1, 2, 4, 8] ++ [16] = [1, 2, 4, 8, 16] by rfl,
    N_1_2_4_8_9, N_1_2_4_8_10, N_1_2_4_8_12, N_1_2_4_8_16]
  rfl

private theorem N_1_2_4_candidates :
    candidates 11034 12 4 [1, 2, 4] = [5, 6, 8] := by decide
theorem N_1_2_4 : search 11034 13 [1, 2, 4] = false := by
  rw [search_step (target := 11034) (r := 12) (last := 4)
    (c := [1, 2, 4]) (by decide) (by decide) (by decide), N_1_2_4_candidates]
  rw [List.any_cons, List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2, 4] ++ [5] = [1, 2, 4, 5] by rfl,
    show [1, 2, 4] ++ [6] = [1, 2, 4, 6] by rfl,
    show [1, 2, 4] ++ [8] = [1, 2, 4, 8] by rfl,
    N_1_2_4_5, N_1_2_4_6, N_1_2_4_8]
  rfl

private theorem N_1_2_candidates :
    candidates 11034 13 2 [1, 2] = [3, 4] := by decide
theorem N_1_2 : search 11034 14 [1, 2] = false := by
  rw [search_step (target := 11034) (r := 13) (last := 2)
    (c := [1, 2]) (by decide) (by decide) (by decide), N_1_2_candidates]
  rw [List.any_cons, List.any_cons, List.any_nil]
  rw [show [1, 2] ++ [3] = [1, 2, 3] by rfl,
    show [1, 2] ++ [4] = [1, 2, 4] by rfl,
    N_1_2_3, N_1_2_4]
  rfl

private theorem N_1_candidates :
    candidates 11034 14 1 [1] = [2] := by decide
theorem N_1 : search 11034 15 [1] = false := by
  rw [search_step (target := 11034) (r := 14) (last := 1)
    (c := [1]) (by decide) (by decide) (by decide), N_1_candidates]
  rw [List.any_cons, List.any_nil]
  rw [show [1] ++ [2] = [1, 2] by rfl,
    N_1_2]
  rfl

open ScholzTreeLower
theorem lower_11034 : 15 < additionChainLength 11034 :=
  false_search_lower (by decide) N_1

namespace ScholzTallFastCase

theorem upper_11034 : additionChainLength 11034 ≤ 16 := by
  exact additionChainLength_le
    [1, 2, 4, 8, 9, 17, 26, 43, 86, 172, 344, 688, 1376, 2752,
      5504, 11008, 11034]
    (by decide) rfl rfl

theorem upper_5517 : additionChainLength 5517 ≤ 16 := by
  exact additionChainLength_le
    [1, 2, 4, 8, 12, 13, 26, 39, 43, 86, 172, 344, 688, 1376, 2752,
      5504, 5517]
    (by decide) rfl rfl


end ScholzTallFastCase

namespace ScholzTallCase

theorem mersenne_upper_11034 : additionChainLength (2 ^ 11034 - 1) ≤ 11049 := by
  have h := ScholzTall.tall_double_mersenne_bound 1 3 (by decide) (by decide)
  have he : ScholzTall.tallDouble 1 3 = 11034 := by decide
  rw [he] at h
  exact h

theorem scholz_11034_of_lower (h : 15 < additionChainLength 11034) :
    additionChainLength (2 ^ 11034 - 1) ≤ 11034 - 1 + additionChainLength 11034 := by
  have hu := mersenne_upper_11034
  omega

end ScholzTallCase

namespace ScholzTallCase

theorem length_11034 : additionChainLength 11034 = 16 :=
  Nat.le_antisymm ScholzTallFastCase.upper_11034 lower_11034

theorem scholz_11034 : additionChainLength (2 ^ 11034 - 1) ≤
    11034 - 1 + additionChainLength 11034 :=
  scholz_11034_of_lower lower_11034

end ScholzTallCase

#print axioms ScholzTallCase.length_11034

#print axioms ScholzTallCase.scholz_11034
