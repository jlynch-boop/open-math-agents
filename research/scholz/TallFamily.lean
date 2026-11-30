import FormalConjecturesForMathlib.NumberTheory.AdditionChain
import Mathlib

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


#print axioms ScholzTall.tall_double_mersenne_bound

