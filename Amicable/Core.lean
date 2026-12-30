/-
Amicable pairs: core definitions, bridge to the Formal Conjectures predicate,
and the coprime multiplicative divisor-sum generation criterion.
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Amicable

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Verbatim copy of the Formal Conjectures predicate
(`FormalConjecturesForMathlib/NumberTheory/Amicable.lean`):
`σ 1 a = a + b`, `σ 1 b = a + b`, `a ≠ b`. -/
structure IsAmicable (a b : ℕ) : Prop where
  left : σ 1 a = a + b
  right : σ 1 b = a + b
  ne : a ≠ b

/-- The genuine sum of all positive divisors. -/
def sig (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

theorem sig_eq_sigma (n : ℕ) : sig n = σ 1 n := (sigma_one_apply n).symm

/-- Classical distinct-positive amicable pair, stated with the explicit divisor sum. -/
def AmicablePair (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a ≠ b ∧ sig a = a + b ∧ sig b = a + b

theorem IsAmicable.left_pos {a b : ℕ} (h : IsAmicable a b) : 0 < a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h1 := h.left
    simp at h1
    exact absurd h1 h.ne
  · exact ha

theorem IsAmicable.symm {a b : ℕ} (h : IsAmicable a b) : IsAmicable b a :=
  ⟨by rw [h.right, Nat.add_comm], by rw [h.left, Nat.add_comm], h.ne.symm⟩

theorem isAmicable_comm {a b : ℕ} : IsAmicable a b ↔ IsAmicable b a :=
  ⟨IsAmicable.symm, IsAmicable.symm⟩

theorem IsAmicable.right_pos {a b : ℕ} (h : IsAmicable a b) : 0 < b := h.symm.left_pos

/-- Bridge: the source predicate (no explicit positivity) is equivalent to the classical
distinct-positive formulation with the explicit divisor sum. -/
theorem isAmicable_iff_amicablePair {a b : ℕ} : IsAmicable a b ↔ AmicablePair a b := by
  constructor
  · intro h
    exact ⟨h.left_pos, h.right_pos, h.ne, by rw [sig_eq_sigma]; exact h.left,
      by rw [sig_eq_sigma]; exact h.right⟩
  · rintro ⟨_, _, hne, ha, hb⟩
    exact ⟨by rw [← sig_eq_sigma]; exact ha, by rw [← sig_eq_sigma]; exact hb, hne⟩

/-- Common divisor sum. -/
theorem IsAmicable.sigma_eq {a b : ℕ} (h : IsAmicable a b) : σ 1 a = σ 1 b := by
  rw [h.left, h.right]

/-- Ordered pair: the smaller member is strictly abundant. -/
theorem IsAmicable.abundant_of_lt {a b : ℕ} (h : IsAmicable a b) (hab : a < b) :
    2 * a < σ 1 a := by
  rw [h.left]; omega

/-- Ordered pair: the larger member is strictly deficient. -/
theorem IsAmicable.deficient_of_lt {a b : ℕ} (h : IsAmicable a b) (hab : a < b) :
    σ 1 b < 2 * b := by
  rw [h.right]; omega

/-- Reciprocal abundancy identity `a/σ(a) + b/σ(b) = 1` over `ℚ`. -/
theorem IsAmicable.reciprocal_abundancy {a b : ℕ} (h : IsAmicable a b) :
    (a : ℚ) / (σ 1 a : ℕ) + (b : ℚ) / (σ 1 b : ℕ) = 1 := by
  have ha := h.left_pos
  rw [h.left, h.right]
  have hpos : (0 : ℚ) < ((a + b : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < a + b)
  rw [← add_div, div_eq_one_iff_eq hpos.ne']
  push_cast; ring

/-! ### Multiplicative evaluation -/

theorem sigma_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    σ 1 (m * n) = σ 1 m * σ 1 n :=
  isMultiplicative_sigma.map_mul_of_coprime h

theorem sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  have := sigma_one_apply_prime_pow (i := 1) hp
  simp [Finset.sum_range_succ] at this
  rw [this, Nat.add_comm]

/-- Reusable evaluation: `σ(A p q) = σ(A) (p+1)(q+1)` and `σ(A r) = σ(A) (r+1)`. -/
theorem sigma_mul_two_primes {A p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hAp : A.Coprime p) (hAq : A.Coprime q) :
    σ 1 (A * p * q) = σ 1 A * ((p + 1) * (q + 1)) := by
  rw [Nat.mul_assoc, sigma_mul_of_coprime (Nat.Coprime.mul_right hAp hAq),
    sigma_mul_of_coprime ((Nat.coprime_primes hp hq).2 hpq), sigma_prime hp, sigma_prime hq]

theorem sigma_mul_prime {A r : ℕ} (hr : r.Prime) (hAr : A.Coprime r) :
    σ 1 (A * r) = σ 1 A * (r + 1) := by
  rw [sigma_mul_of_coprime hAr, sigma_prime hr]

/-- Successor-form generation criterion. With `P = p+1`, `Q = q+1`:
if `σ(A)+1 = 2A`, `r+1 = PQ`, `A(P+Q) = PQ`, primes `p ≠ q`, `r` and `A` coprime to
`p, q, r`, then `(A p q, A r)` is amicable. No divisor-sum identity is assumed. -/
theorem amicable_of_criterion {A p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hAp : A.Coprime p) (hAq : A.Coprime q) (hAr : A.Coprime r)
    (hS : σ 1 A + 1 = 2 * A) (hR : r + 1 = (p + 1) * (q + 1))
    (hbal : A * ((p + 1) + (q + 1)) = (p + 1) * (q + 1)) :
    IsAmicable (A * p * q) (A * r) := by
  have hA : 0 < A := by
    rcases Nat.eq_zero_or_pos A with rfl | h
    · simp at hS
    · exact h
  have key : A * p * q + A * r = σ 1 A * ((p + 1) * (q + 1)) := by
    have : ((A * p * q + A * r : ℕ) : ℤ) = ((σ 1 A * ((p + 1) * (q + 1)) : ℕ) : ℤ) := by
      have hS' : ((σ 1 A : ℕ) : ℤ) + 1 = 2 * (A : ℤ) := by exact_mod_cast hS
      have hR' : (r : ℤ) + 1 = ((p : ℤ) + 1) * ((q : ℤ) + 1) := by exact_mod_cast hR
      have hb' : (A : ℤ) * (((p : ℤ) + 1) + ((q : ℤ) + 1)) = ((p : ℤ) + 1) * ((q : ℤ) + 1) := by
        exact_mod_cast hbal
      push_cast
      linear_combination (A : ℤ) * hR' - (((p : ℤ) + 1) * ((q : ℤ) + 1)) * hS' - hb'
    exact_mod_cast this
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hlt : A * p * q < A * r := by
    rw [Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ hA
    nlinarith
  refine ⟨?_, ?_, hlt.ne⟩
  · rw [sigma_mul_two_primes hp hq hpq hAp hAq, key]
  · rw [sigma_mul_prime hr hAr, hR, key]

end Amicable
