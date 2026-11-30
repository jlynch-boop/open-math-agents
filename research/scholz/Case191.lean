import FormalConjectures.Wikipedia.ScholzConjecture

namespace Case191

private def hasSum (c : List ℕ) (y : ℕ) : Bool :=
  decide (∃ a ∈ c, ∃ b ∈ c, y = a + b)

private def allowed (target remaining last : ℕ) (c : List ℕ) (y : ℕ) : Bool :=
  (last < y) && (y ≤ 2 * last) && (target ≤ y * 2 ^ remaining) && hasSum c y

private def search (target : ℕ) : ℕ → List ℕ → Bool
  | _, [] => false
  | 0, c => c.getLast? == some target
  | remaining + 1, c =>
      match c.getLast? with
      | none => false
      | some last =>
          if last == target then true
          else if target ≤ last * 2 ^ (remaining + 1) then
            (List.range (target + 1)).any
              (fun y => allowed target remaining last c y &&
                search target remaining (c ++ [y]))
          else false

private theorem allowed_eq_true {target remaining last y : ℕ} {c : List ℕ} :
    allowed target remaining last c y = true ↔
      last < y ∧ y ≤ 2 * last ∧ target ≤ y * 2 ^ remaining ∧
        (∃ a ∈ c, ∃ b ∈ c, y = a + b) := by
  simp [allowed, hasSum, and_assoc]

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
      have hallow : allowed target r (p.getLast hp) p y = true := by
        rw [allowed_eq_true]
        refine ⟨hlt, ?_, ?_, hsum⟩
        · simpa [Nat.mul_comm] using hnext
        · subst target
          exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      have hany : (List.range (target + 1)).any
          (fun z => allowed target r (p.getLast hp) p z &&
            search target r (p ++ [z])) = true := by
        rw [List.any_eq_true]
        refine ⟨y, ?_, ?_⟩
        · rw [List.mem_range]
          omega
        · rw [hallow]
          have hsearch : search target r (p ++ [y]) = true := by
            rw [← hyt]
            cases r <;> simp [search]
          simp [hsearch]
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
              (List.range (target + 1)).any
                (fun z => allowed target r (p.getLast hp) p z &&
                  search target r (p ++ [z]))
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
      have hallow : allowed target r (p.getLast hp) p y = true := by
        rw [allowed_eq_true]
        exact ⟨hlt, by simpa [Nat.mul_comm] using hnext, hreachr, hsum⟩
      have hany : (List.range (target + 1)).any
          (fun z => allowed target r (p.getLast hp) p z &&
            search target r (p ++ [z])) = true := by
        rw [List.any_eq_true]
        refine ⟨y, ?_, ?_⟩
        · rw [List.mem_range]
          have hcne : c ≠ [] := by
            intro hc0
            simp [hc0] at hlast
          have hctarget : c.getLast hcne = target := by
            rw [List.getLast?_eq_some_getLast hcne] at hlast
            exact Option.some.inj hlast
          have hyle : y ≤ c.getLast hcne := by
            apply (hc.2.1.imp le_of_lt).rel_getLast
            rw [hdecomp]
            simp
          rw [hctarget] at hyle
          omega
        · rw [hallow, hi]
          simp
      have hroot : target ≤ p.getLast hp * 2 ^ (r + 1) := by
        calc
          target ≤ y * 2 ^ r := hreachr
          _ ≤ (2 * p.getLast hp) * 2 ^ r := Nat.mul_le_mul_right _ hnext
          _ = p.getLast hp * 2 ^ (r + 1) := by
            simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      simp [search, hlastp, hroot, hany]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem search_382_false : search 382 10 [1] = false := by decide +kernel

private def exponentChain382 : List ℕ :=
  [1, 2, 4, 8, 16, 17, 33, 50, 83, 166, 332, 382]

theorem lower_382 : 11 ≤ additionChainLength 382 := by
  by_contra hnot
  have hle : additionChainLength 382 ≤ 10 := by omega
  have hne : (additionChainSteps 382).Nonempty := by
    apply additionChainSteps_nonempty exponentChain382 <;> decide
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
    have htlen : t.length ≤ 10 := by
      simp only [List.length_cons] at hlen
      omega
    have hs := search_prefix (target := 382) (remaining := 10)
      (c := 1 :: t) (p := [1]) (q := t) hc (by simp) (by simp) htne htlen hlast
    rw [search_382_false] at hs
    simp at hs

private theorem checkChain (c : List ℕ) (split : ℕ → ℕ)
    (h₁ : c.head? = some 1) (hs : c.Pairwise (· < ·))
    (h : ∀ x ∈ c, x ≠ 1 → split x ≤ x ∧ split x ∈ c ∧ x - split x ∈ c) :
    IsAdditionChain c := by
  refine ⟨h₁, hs, ?_⟩
  intro x hx hne
  obtain ⟨hle, hy, hz⟩ := h x hx hne
  exact ⟨_, hy, _, hz, by omega⟩

private def segment (a b : ℕ) : List ℕ :=
  ((List.range b).map fun j => (2^a-1)*2^(j+1)) ++ [2^(a+b)-1]

private def chain : List ℕ :=
  [1] ++ segment 1 1 ++ segment 2 2 ++ segment 4 4 ++ segment 8 8 ++
    segment 16 1 ++ segment 17 16 ++ segment 33 17 ++ segment 50 33 ++
    segment 83 83 ++ segment 166 166 ++ segment 332 50

private def split (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2
  else if x = 2^2-1 then 2^1-1
  else if x = 2^4-1 then 2^2-1
  else if x = 2^8-1 then 2^4-1
  else if x = 2^16-1 then 2^8-1
  else if x = 2^17-1 then 2^1-1
  else if x = 2^33-1 then 2^16-1
  else if x = 2^50-1 then 2^17-1
  else if x = 2^83-1 then 2^33-1
  else if x = 2^166-1 then 2^83-1
  else if x = 2^332-1 then 2^166-1
  else if x = 2^382-1 then 2^50-1
  else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem mersenne382_upper : additionChainLength (2^382-1) ≤ 392 := by
  apply additionChainLength_le chain (checkChain chain split (by decide +kernel)
    (by decide +kernel) (by decide +kernel)) <;> decide +kernel

private def witnessExponentChain : List ℕ :=
  [1, 2, 4, 8, 16, 17, 33, 50, 83, 166, 332, 382]

theorem exponent382_upper : additionChainLength 382 ≤ 11 := by
  apply additionChainLength_le witnessExponentChain <;> decide +kernel

theorem length382_eq : additionChainLength 382 = 11 := by
  have hlo := lower_382
  have hup := exponent382_upper
  omega

theorem scholz_2_mul_191 :
    additionChainLength (2 ^ (2 * 191) - 1) ≤
      2 * 191 - 1 + additionChainLength (2 * 191) := by
  calc
    additionChainLength (2 ^ (2 * 191) - 1) ≤ 392 := by
      simpa using mersenne382_upper
    _ = 2 * 191 - 1 + additionChainLength (2 * 191) := by
      norm_num [length382_eq]

end Case191

#print axioms Case191.length382_eq
#print axioms Case191.scholz_2_mul_191
