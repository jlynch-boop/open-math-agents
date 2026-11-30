import Mathlib
import FormalConjecturesForMathlib.NumberTheory.AdditionChain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union

set_option autoImplicit false

namespace IndexedShifted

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
    exact le_antisymm (htop _ (memc.mp (List.getLast_mem hne)))
      (hle.rel_getLast (memc.mpr hn))
  refine additionChainLength_le c ⟨hhead, hp, ?_⟩ hlast ?_
  · intro x hx hx1
    obtain ⟨a, ha, b, hb, e⟩ := hstep x (memc.mp hx) hx1
    exact ⟨a, memc.mpr ha, b, memc.mpr hb, e⟩
  · change S.sort.length = S.card - 1 + 1
    rw [Finset.length_sort]
    have := Finset.card_pos.mpr ⟨1, hone⟩
    omega

private def values {ι : Type} (W B : ι → ℕ) (i : ι) : Finset ℕ :=
  (Finset.range (B i + 1)).image (fun k => W i * 2 ^ k)

/-- Indexed finite-row addition-chain certificate.

Each row contributes all shifts up to its capacity. The proof uses the union of
those shifted rows and only cardinal inequalities; it does not enumerate any
capacity in the kernel.
-/
theorem indexed_bound
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (W B : ι → ℕ) (iOne iTarget : ι) (T : ℕ)
    (hOne : W iOne = 1) (hTarget : W iTarget = T)
    (hPos : ∀ i, 0 < W i)
    (hTop : ∀ i, W i * 2 ^ B i ≤ T)
    (hStep : ∀ i, i ≠ iOne →
      ∃ b c : ι, ∃ p ≤ B b, ∃ q ≤ B c,
        W i = W b * 2 ^ p + W c * 2 ^ q) :
    additionChainLength T ≤ Fintype.card ι - 1 + ∑ i, B i := by
  let S : Finset ℕ := Finset.univ.biUnion (values W B)
  have mem {i : ι} {k : ℕ} (hk : k ≤ B i) : W i * 2 ^ k ∈ S := by
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr (by omega), rfl⟩⟩
  have base {i : ι} : W i ∈ S := by
    simpa using mem (i := i) (k := 0) (Nat.zero_le _)
  have hbound := additionChainLength_le_card_sub_one (S := S) (n := T) (by
    intro s hs
    obtain ⟨i, hi, hs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    exact Nat.mul_pos (hPos i) (Nat.two_pow_pos _)) (by
      simpa [hOne] using (base (i := iOne))) (by
      simpa [hTarget] using (base (i := iTarget))) (by
    intro s hs
    obtain ⟨i, hi, hs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    exact (Nat.mul_le_mul_left (W i)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))).trans
      (hTop i)) (by
    intro s hs hne
    obtain ⟨i, hi, hs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    cases k with
    | zero =>
      simp only [pow_zero, mul_one] at *
      have hiOne : i ≠ iOne := by
        intro hii
        subst i
        exact hne (by simpa [hOne])
      obtain ⟨b, c, p, hp, q, hq, e⟩ := hStep i hiOne
      exact ⟨W b * 2 ^ p, mem hp, W c * 2 ^ q, mem hq, e⟩
    | succ k =>
      have prev := mem (i := i) (k := k) (by
        have := Finset.mem_range.mp hk
        omega)
      exact ⟨_, prev, _, prev, by
        simp [pow_succ, Nat.mul_two, Nat.mul_add]
        ⟩)
  have count : S.card ≤ ∑ i : ι, (B i + 1) := by
    refine Finset.card_biUnion_le.trans ?_
    exact Finset.sum_le_sum fun i _ =>
      Finset.card_image_le.trans_eq (Finset.card_range _)
  have hcard : 0 < Fintype.card ι := by
    have h := Finset.card_pos.mpr ⟨iOne, Finset.mem_univ _⟩
    simpa using h
  rw [Finset.sum_add_distrib] at count
  simp at count
  omega

abbrev Row29 := Fin 29

end IndexedShifted

#print axioms IndexedShifted.indexed_bound

set_option maxHeartbeats 4000000
/-! Indexed proof data transcribed from Neill Clift, https://www.additionchains.com/Repair.html .
The one intermediate entry which is not a shifted Mersenne number repairs the non-Hansen chain.
The exponent-chain optimality claim is not needed for this upper bound. -/
namespace RepairExample
private def value (i : Fin 29) : ℕ :=
  match i.val with
  | 0 => (2^1 - 1) * 2^0
  | 1 => (2^2 - 1) * 2^0
  | 2 => (2^4 - 1) * 2^0
  | 3 => (2^8 - 1) * 2^0
  | 4 => (2^16 - 1) * 2^0
  | 5 => (2^32 - 1) * 2^0
  | 6 => (2^64 - 1) * 2^0
  | 7 => (2^128 - 1) * 2^0
  | 8 => (2^128-1) + (2^64-1)*2^64
  | 9 => (2^65 - 1) * 2^64
  | 10 => (2^97 - 1) * 2^32
  | 11 => (2^225 - 1) * 2^0
  | 12 => (2^353 - 1) * 2^0
  | 13 => (2^706 - 1) * 2^0
  | 14 => (2^1412 - 1) * 2^0
  | 15 => (2^2824 - 1) * 2^0
  | 16 => (2^5648 - 1) * 2^0
  | 17 => (2^11296 - 1) * 2^0
  | 18 => (2^22592 - 1) * 2^0
  | 19 => (2^45184 - 1) * 2^0
  | 20 => (2^90368 - 1) * 2^0
  | 21 => (2^180736 - 1) * 2^0
  | 22 => (2^180801 - 1) * 2^64
  | 23 => (2^361537 - 1) * 2^0
  | 24 => (2^723074 - 1) * 2^0
  | 25 => (2^1446148 - 1) * 2^0
  | 26 => (2^2892296 - 1) * 2^0
  | 27 => (2^2892393 - 1) * 2^32
  | 28 => (2^5784689 - 1) * 2^0
  | _ => 1

private def capacity (i : Fin 29) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 96
  | 11 => 128
  | 12 => 353
  | 13 => 706
  | 14 => 1412
  | 15 => 2824
  | 16 => 5648
  | 17 => 11296
  | 18 => 22592
  | 19 => 45184
  | 20 => 90368
  | 21 => 129
  | 22 => 180672
  | 23 => 361537
  | 24 => 723074
  | 25 => 1446148
  | 26 => 129
  | 27 => 2892264
  | 28 => 0
  | _ => 0

private def leftRow (i : Fin 29) : Fin 29 :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 6
  | 8 => 7
  | 9 => 8
  | 10 => 9
  | 11 => 10
  | 12 => 11
  | 13 => 12
  | 14 => 13
  | 15 => 14
  | 16 => 15
  | 17 => 16
  | 18 => 17
  | 19 => 18
  | 20 => 19
  | 21 => 20
  | 22 => 21
  | 23 => 22
  | 24 => 23
  | 25 => 24
  | 26 => 25
  | 27 => 26
  | 28 => 27
  | _ => 0

private def leftShift (i : Fin 29) : ℕ :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 8
  | 5 => 16
  | 6 => 32
  | 7 => 64
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 96
  | 12 => 128
  | 13 => 353
  | 14 => 706
  | 15 => 1412
  | 16 => 2824
  | 17 => 5648
  | 18 => 11296
  | 19 => 22592
  | 20 => 45184
  | 21 => 90368
  | 22 => 129
  | 23 => 180672
  | 24 => 361537
  | 25 => 723074
  | 26 => 1446148
  | 27 => 129
  | 28 => 2892264
  | _ => 0

private def rightRow (i : Fin 29) : Fin 29 :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 6
  | 8 => 6
  | 9 => 0
  | 10 => 5
  | 11 => 7
  | 12 => 7
  | 13 => 12
  | 14 => 13
  | 15 => 14
  | 16 => 15
  | 17 => 16
  | 18 => 17
  | 19 => 18
  | 20 => 19
  | 21 => 20
  | 22 => 9
  | 23 => 21
  | 24 => 23
  | 25 => 24
  | 26 => 25
  | 27 => 10
  | 28 => 26
  | _ => 0

private def rightShift (i : Fin 29) : ℕ :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 64
  | 9 => 0
  | 10 => 32
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | 23 => 0
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | _ => 0

private theorem row_ok : ∀ i : Fin 29, i ≠ 0 →
    leftShift i ≤ capacity (leftRow i) ∧ rightShift i ≤ capacity (rightRow i) ∧
    value i = value (leftRow i) * 2^(leftShift i) + value (rightRow i) * 2^(rightShift i) := by
  decide +kernel

private theorem row_bounds : ∀ i : Fin 29, 0 < value i ∧ value i * 2^(capacity i) ≤ 2^5784689-1 := by
  decide +kernel

private theorem count : 29-1+(∑ i : Fin 29, capacity i) = 5784715 := by decide +kernel

/-- Formal upper bound for the first non-Hansen exponent in Clift's tables. -/
theorem clift_upper : additionChainLength (2^5784689-1) ≤ 5784715 := by
  have h := IndexedShifted.indexed_bound value capacity (0:Fin 29) 28 (2^5784689-1)
    (by decide +kernel) (by decide +kernel) (fun i => (row_bounds i).1)
    (fun i => (row_bounds i).2) (fun i hi => by
      obtain ⟨p,q,e⟩ := row_ok i hi
      exact ⟨leftRow i,rightRow i,leftShift i,p,rightShift i,q,e⟩)
  simpa only [Fintype.card_fin, count] using h

end RepairExample
#print axioms RepairExample.clift_upper
