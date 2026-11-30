import TallFamily
import TallLowerArithmetic

/-!
Conditional bridge only.

The lower-bound premise below is the classical two-small-step consequence
used in this family: Thurber, *The Scholz-Brauer problem on addition chains*,
Pacific J. Math. 49 (1973), 229--245, pp. 229, 231, records Knuth's Theorem C
that binary weight at least five forces at least three small steps.  This file
does not formalize that classification and does not assert the premise as a
theorem.  It is an explicit hypothesis supplied to the bridge.

TallFamily supplies the unconditional upper bound, while
TallLowerArithmetic supplies the exact `Nat.log` and seven-bit certificates.
The definitional equality between their two names for Tall's doubled exponent
is proved below before the certificates are combined.
-/

set_option autoImplicit false

namespace ScholzTallBridge

theorem tallA_eq_tallDouble (m k : ℕ) :
    ScholzTallArithmetic.tallA m k = ScholzTall.tallDouble m k := by
  rfl

theorem conditional_scholz_inequality
    (H : ∀ {a : ℕ}, 0 < a → 5 ≤ a.bits.count true →
      Nat.log 2 a + 3 ≤ additionChainLength a)
    (m k : ℕ) (hm : 0 < m) (hk : 3 ≤ k) :
    additionChainLength (2 ^ (ScholzTall.tallDouble m k) - 1) ≤
      ScholzTall.tallDouble m k - 1 +
        additionChainLength (ScholzTall.tallDouble m k) := by
  have hApos : 0 < ScholzTallArithmetic.tallA m k := by
    dsimp [ScholzTallArithmetic.tallA, ScholzTallArithmetic.c3,
      ScholzTallArithmetic.c4, ScholzTallArithmetic.span]
    positivity
  have hbits : (ScholzTallArithmetic.tallA m k).bits.count true = 7 := by
    simpa [ScholzTallArithmetic.binaryWeight] using
      (ScholzTallArithmetic.binaryWeight_tallA m k hm)
  have hfive : 5 ≤ (ScholzTallArithmetic.tallA m k).bits.count true := by
    rw [hbits]
    omega
  have hlow := H hApos hfive
  have hlog := ScholzTallArithmetic.tallA_log m k hm
  have hlink := tallA_eq_tallDouble m k
  have hlow' : Nat.log 2 (ScholzTall.tallDouble m k) + 3 ≤
      additionChainLength (ScholzTall.tallDouble m k) := by
    simpa [hlink] using hlow
  have hlog' : Nat.log 2 (ScholzTall.tallDouble m k) = 2 * m + k + 8 := by
    simpa [hlink] using hlog
  have hcost : 2 * m + k + 11 ≤
      additionChainLength (ScholzTall.tallDouble m k) := by
    omega
  have hu := ScholzTall.tall_double_mersenne_bound m k hm hk
  have hAone : 1 ≤ ScholzTall.tallDouble m k := by
    rw [← hlink]
    omega
  omega

end ScholzTallBridge

#print axioms ScholzTallBridge.conditional_scholz_inequality
