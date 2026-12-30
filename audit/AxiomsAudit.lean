import Amicable
open Amicable
-- Core
#print axioms Amicable.sig_eq_sigma
#print axioms Amicable.IsAmicable.left_pos
#print axioms Amicable.IsAmicable.symm
#print axioms Amicable.isAmicable_comm
#print axioms Amicable.IsAmicable.right_pos
#print axioms Amicable.isAmicable_iff_amicablePair
#print axioms Amicable.IsAmicable.sigma_eq
#print axioms Amicable.IsAmicable.abundant_of_lt
#print axioms Amicable.IsAmicable.deficient_of_lt
#print axioms Amicable.IsAmicable.reciprocal_abundancy
#print axioms Amicable.sigma_mul_of_coprime
#print axioms Amicable.sigma_prime
#print axioms Amicable.sigma_mul_two_primes
#print axioms Amicable.sigma_mul_prime
#print axioms Amicable.amicable_of_criterion
-- Generation
#print axioms Amicable.sigma_two_pow_succ
#print axioms Amicable.coprime_two_pow_of_odd
#print axioms Amicable.euler_rule
#print axioms Amicable.thabit_rule
#print axioms Amicable.bilinear_iff_factorization
#print axioms Amicable.bilinear_factors_pos
#print axioms Amicable.bilinear_factor_dvd
#print axioms Amicable.bilinear_bound
#print axioms Amicable.amicable_iff_sigma_product
#print axioms Amicable.balance_iff_int
#print axioms Amicable.amicable_iff_euler_balance
#print axioms Amicable.IsAmicable.base_deficient
#print axioms Amicable.euler_order
#print axioms Amicable.IsAmicable.base_factorization
#print axioms Amicable.amicable_two_pow_iff
#print axioms Amicable.ordered_prime_pow_factors
#print axioms Amicable.ordered_two_pow_factors
#print axioms Amicable.euler_converse
-- Examples
#print axioms Amicable.sigma_4
#print axioms Amicable.sigma_16
#print axioms Amicable.sigma_32
#print axioms Amicable.sigma_121
#print axioms Amicable.sigma_apq
#print axioms Amicable.sigma_ar
#print axioms Amicable.sigma_220
#print axioms Amicable.sigma_284
#print axioms Amicable.sigma_1184
#print axioms Amicable.sigma_1210
#print axioms Amicable.sigma_2620
#print axioms Amicable.sigma_2924
#print axioms Amicable.sigma_5020
#print axioms Amicable.sigma_5564
#print axioms Amicable.sigma_17296
#print axioms Amicable.sigma_18416
#print axioms Amicable.amicable_220_284
#print axioms Amicable.amicable_1184_1210
#print axioms Amicable.amicable_2620_2924
#print axioms Amicable.amicable_5020_5564
#print axioms Amicable.amicable_17296_18416
#print axioms Amicable.five_pairs_amicablePair
#print axioms Amicable.thabit_k2
#print axioms Amicable.thabit_k4
#print axioms Amicable.thabit_k7
-- Structure
#print axioms Amicable.geom_succ_form
#print axioms Amicable.sigma_prime_pow_lt
#print axioms Amicable.IsAmicable.smaller_not_prime_pow
#print axioms Amicable.IsAmicable.not_both_prime_pow
#print axioms Amicable.IsAmicable.left_ne_one
#print axioms Amicable.IsAmicable.left_not_prime
#print axioms Amicable.IsAmicable.right_not_prime
#print axioms Amicable.IsAmicable.prime_pow_partner
#print axioms Amicable.IsAmicable.two_pow_partner
-- Parity
#print axioms Amicable.geom_sum_mod_two
#print axioms Amicable.isSquare_of_odd_of_sigma_odd
#print axioms Amicable.IsAmicable.right_ne_two_pow
#print axioms Amicable.IsAmicable.left_ne_two_pow
#print axioms Amicable.IsAmicable.isSquare_of_odd_of_even
#print axioms Amicable.IsAmicable.isSquare_of_even_of_odd
-- source-statement correspondence: our structure has exactly the source fields
example (a b : ℕ) : IsAmicable a b ↔
    (ArithmeticFunction.sigma 1 a = a + b ∧ ArithmeticFunction.sigma 1 b = a + b ∧ a ≠ b) :=
  ⟨fun h => ⟨h.left, h.right, h.ne⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
