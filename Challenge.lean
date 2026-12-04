module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.FieldTheory.Separable
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

namespace OeisA163940

noncomputable def colDenom (p : ℕ) : PowerSeries ℤ :=
  if p ≤ 1 then 1
  else
    (1 - PowerSeries.C ((p - 1 : ℕ) : ℤ) * PowerSeries.X) ^ 2 *
      ∏ k ∈ Finset.Icc 1 (p - 2), (1 - PowerSeries.C (k : ℤ) * PowerSeries.X)

def IsMeijerTriangle (U : ℕ → ℕ → ℕ) : Prop :=
  (∀ n k : ℕ, n < k → U n k = 0) ∧
    ∀ p : ℕ, 1 ≤ p →
      PowerSeries.mk (fun r => (U (p - 1 + r) r : ℤ)) * colDenom p = 1

def revT : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => (m + 1) * revT n (m + 1) + Nat.stirlingSecond (n + 1) (m + 1)

def T (n k : ℕ) : ℕ :=
  if k ≤ n then revT n (n - k) else 0

def gould (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), T n k

def bell (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), Nat.stirlingSecond n m

def HasSingletonLastBlock {s : Finset ℕ} (P : Finpartition s) : Prop :=
  ∃ B ∈ P.parts, B.card = 1 ∧ ∀ C ∈ P.parts, ∀ b ∈ B, ∃ c ∈ C, c ≤ b

instance instDecidableHasSingletonLastBlock {s : Finset ℕ} :
    DecidablePred (@HasSingletonLastBlock s) :=
  fun P => inferInstanceAs
    (Decidable (∃ B ∈ P.parts, B.card = 1 ∧ ∀ C ∈ P.parts, ∀ b ∈ B, ∃ c ∈ C, c ≤ b))

theorem isMeijerTriangle_T : IsMeijerTriangle T := by
  sorry

theorem eq_T_of_isMeijerTriangle {U : ℕ → ℕ → ℕ} (hU : IsMeijerTriangle U) (n k : ℕ) :
    U n k = T n k := by
  sorry

theorem existsUnique_isMeijerTriangle : ∃! U : ℕ → ℕ → ℕ, IsMeijerTriangle U := by
  sorry

theorem T_conv_stirlingSecond {n k : ℕ} (hk : k ≤ n) :
    T n k = ∑ r ∈ Finset.range (k + 1), (n - k) ^ r * Nat.stirlingSecond (n - r) (n - k) := by
  sorry

theorem T_boundary_and_pos :
    (∀ n : ℕ, T n 0 = 1) ∧
      (∀ n : ℕ, 1 ≤ n → T n n = 0) ∧
      (∀ n : ℕ, 1 ≤ n → T n (n - 1) = n) ∧
      (∀ n : ℕ, 2 ≤ n → T n (n - 2) = (n - 2) * 2 ^ (n - 1) + 1) ∧
      (∀ n : ℕ, 1 ≤ n → 2 * T n 1 = (n - 1) * (n + 2)) ∧
      (∀ n k : ℕ, k < n → 0 < T n k) := by
  sorry

theorem T_initial_rows :
    T 0 0 = 1 ∧
      T 1 0 = 1 ∧ T 1 1 = 0 ∧
      T 2 0 = 1 ∧ T 2 1 = 2 ∧ T 2 2 = 0 ∧
      T 3 0 = 1 ∧ T 3 1 = 5 ∧ T 3 2 = 3 ∧ T 3 3 = 0 ∧
      T 4 0 = 1 ∧ T 4 1 = 9 ∧ T 4 2 = 17 ∧ T 4 3 = 4 ∧ T 4 4 = 0 ∧
      T 5 0 = 1 ∧ T 5 1 = 14 ∧ T 5 2 = 52 ∧ T 5 3 = 49 ∧ T 5 4 = 5 ∧ T 5 5 = 0 ∧
      gould 0 = 1 ∧ gould 1 = 1 ∧ gould 2 = 3 ∧ gould 3 = 9 ∧ gould 4 = 31 ∧ gould 5 = 121 := by
  sorry

theorem card_singletonLastBlock_partitions {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun P : Finpartition (Finset.Icc 1 (n + 1)) =>
      P.parts.card = n - k + 1 ∧ HasSingletonLastBlock P)).card = T n k := by
  sorry

theorem card_all_singletonLastBlock_partitions (n : ℕ) :
    (Finset.univ.filter
      (fun P : Finpartition (Finset.Icc 1 (n + 1)) => HasSingletonLastBlock P)).card = gould n := by
  sorry

theorem bala_explicit_stirling {n k : ℕ} (hk : k ≤ n) :
    (T n k : ℤ) = (Nat.stirlingSecond n (n - k) : ℤ) +
      ((n - k : ℕ) : ℤ) * ∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ j * (Nat.stirlingSecond n (n + 1 + j - k) : ℤ) * (Nat.factorial j : ℤ) := by
  sorry

theorem T_eq_shifted_stirling_sum {n k : ℕ} (hk : k ≤ n) :
    (T n k : ℤ) = ∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ j * (Nat.factorial j : ℤ) * (Nat.stirlingSecond (n + 1) (n + 1 + j - k) : ℤ) := by
  sorry

noncomputable def rowPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (T n k : ℤ) * Polynomial.X ^ k

noncomputable def revRowPoly (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n + 1), Polynomial.C (revT n m : ℤ) * Polynomial.X ^ m

noncomputable def touchardPoly (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n + 1), Polynomial.C (Nat.stirlingSecond n m : ℤ) * Polynomial.X ^ m

noncomputable def recipStirlingPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range n, Polynomial.C (Nat.stirlingSecond n (n - k) : ℤ) * Polynomial.X ^ k

theorem revRowPoly_diff_recurrence (n : ℕ) :
    revRowPoly (n + 1) =
      Polynomial.X * Polynomial.derivative (revRowPoly n) + touchardPoly (n + 1) := by
  sorry

theorem rowPoly_meijer_diff_recurrence (n : ℕ) :
    rowPoly (n + 1) =
      Polynomial.C (n : ℤ) * Polynomial.X * rowPoly n -
        Polynomial.X ^ 2 * Polynomial.derivative (rowPoly n) +
        recipStirlingPoly (n + 1) := by
  sorry

theorem bala_rowPoly_recurrence {n : ℕ} (hn : 1 ≤ n) :
    rowPoly n =
      Polynomial.C (n : ℤ) * Polynomial.X ^ (n - 1) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          Polynomial.C (Nat.choose n (k + 1) : ℤ) * Polynomial.X ^ (n - k - 1) * rowPoly k := by
  sorry

theorem gould_binomial_recurrence {n : ℕ} (hn : 1 ≤ n) :
    gould n = ∑ k ∈ Finset.range n, Nat.choose n (k + 1) * gould k := by
  sorry

theorem dragovich_misic_inverse_recurrence {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (n + 1),
        Polynomial.C ((-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ)) *
          Polynomial.X ^ (n + 1 - j) * rowPoly j =
      Polynomial.C ((-1 : ℤ) ^ (n + 1)) * rowPoly n := by
  sorry

def IsOrderedNegRoots (p : Polynomial ℤ) (m : ℕ) (r : ℕ → ℝ) : Prop :=
  (Polynomial.map (Int.castRingHom ℝ) p).natDegree = m ∧
    (∀ i : ℕ, i + 1 < m → r i < r (i + 1)) ∧
    (∀ i : ℕ, i < m → r i < 0) ∧
    ∀ x : ℝ, Polynomial.aeval x p = 0 ↔ ∃ i : ℕ, i < m ∧ x = r i

noncomputable def pascalPencil (s : ℝ) (N r : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (r + 1),
    Polynomial.C (Nat.choose r j : ℝ) *
      ((if N - r + j = 0 then 0
        else Polynomial.map (Int.castRingHom ℝ) (revRowPoly (N - r + j - 1))) +
        Polynomial.C s * Polynomial.map (Int.castRingHom ℝ) (touchardPoly (N - r + j)))

theorem pascalPencil_real_rooted {s : ℝ} (hs : 0 ≤ s) {N r : ℕ} (hN : 1 ≤ N) (hr : r ≤ N) :
    Polynomial.Splits (pascalPencil s N r) ∧
      (pascalPencil s N r).Separable ∧
      (∀ y : ℝ, (pascalPencil s N r).eval y = 0 → y ≤ 0) ∧
      (r = N → ∀ y : ℝ, (pascalPencil s N r).eval y = 0 → y < 0) := by
  sorry

theorem rowPoly_ordered_neg_roots {n : ℕ} (hn : 1 ≤ n) :
    ∃ r : ℕ → ℝ, IsOrderedNegRoots (rowPoly n) (n - 1) r := by
  sorry

theorem bala_rowPoly_only_real_zeros (n : ℕ) (z : ℂ)
    (hz : Polynomial.aeval z (rowPoly n) = 0) : z.im = 0 := by
  sorry

theorem rowPoly_splits_and_simple_neg_roots (n : ℕ) :
    Polynomial.Splits (Polynomial.map (Int.castRingHom ℝ) (rowPoly n)) ∧
      (Polynomial.map (Int.castRingHom ℝ) (rowPoly n)).Separable ∧
      ∀ x : ℝ, Polynomial.aeval x (rowPoly n) = 0 → x < 0 := by
  sorry

theorem rowPoly_consecutive_strict_interlacing {n : ℕ} (hn : 2 ≤ n) {r r' : ℕ → ℝ}
    (hr : IsOrderedNegRoots (rowPoly n) (n - 1) r)
    (hr' : IsOrderedNegRoots (rowPoly (n + 1)) n r') :
    ∀ i : ℕ, i < n - 1 → r' i < r i ∧ r i < r' (i + 1) := by
  sorry

theorem recipStirlingPoly_ordered_neg_roots {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : ℕ → ℝ, IsOrderedNegRoots (recipStirlingPoly n) (n - 1) b := by
  sorry

theorem rowPoly_touchard_two_sided_sandwich {n : ℕ} (hn : 2 ≤ n) {r b b' : ℕ → ℝ}
    (hr : IsOrderedNegRoots (rowPoly n) (n - 1) r)
    (hb : IsOrderedNegRoots (recipStirlingPoly n) (n - 1) b)
    (hb' : IsOrderedNegRoots (recipStirlingPoly (n + 1)) n b') :
    ∀ i : ℕ, i < n - 1 → b' i < b i ∧ b i < r i ∧ r i < b' (i + 1) := by
  sorry

theorem T_newton_ultra_log_concave {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < n) :
    T n (k - 1) * T n (k + 1) * (Nat.choose (n - 1) k) ^ 2 <
      (T n k) ^ 2 * Nat.choose (n - 1) (k - 1) * Nat.choose (n - 1) (k + 1) := by
  sorry

theorem T_strict_log_concave_and_unimodal {n : ℕ} (hn : 1 ≤ n) :
    (∀ k : ℕ, 1 ≤ k → k + 1 < n → T n (k - 1) * T n (k + 1) < (T n k) ^ 2) ∧
      ∃ m : ℕ, m < n ∧
        (∀ i j : ℕ, i ≤ j → j ≤ m → T n i ≤ T n j) ∧
        (∀ i j : ℕ, m ≤ i → i ≤ j → j ≤ n → T n j ≤ T n i) := by
  sorry

noncomputable def eulerGompertzFn (x : ℝ) : ℝ :=
  ∫ t : ℝ in Set.Ioi 0, x * Real.exp (-t) / (1 + x * t)

noncomputable def gompertzConst : ℝ :=
  ∫ t : ℝ in Set.Ioi 0, Real.exp (-t) / (1 + t)

noncomputable def thetaIter : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | m + 1, f, x => x * deriv (thetaIter m f) x

theorem revRowPoly_laguerre_cauchy_integral (n : ℕ) (y : ℝ) :
    Polynomial.aeval y (revRowPoly n) =
      ∫ t : ℝ in Set.Ioi (0 : ℝ),
        Real.exp (-t) *
          ((Polynomial.aeval y (touchardPoly (n + 1)) -
              Polynomial.aeval (-t) (touchardPoly (n + 1))) / (y + t)) := by
  sorry

theorem meijer_borel_euler_gompertz_identity (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x * Polynomial.aeval x (rowPoly n) -
        Polynomial.aeval x (recipStirlingPoly (n + 1)) * eulerGompertzFn x =
      -x ^ (n + 2) * ∫ t : ℝ in Set.Ioi (0 : ℝ),
        Real.exp (-t) * Polynomial.aeval (-t) (touchardPoly (n + 1)) / (1 + x * t) := by
  sorry

theorem meijer_theta_iter_eulerGompertzFn (n : ℕ) :
    ∀ {x : ℝ}, 0 < x →
      thetaIter (n + 1) eulerGompertzFn x =
        (-1 : ℝ) ^ n *
          (x * Polynomial.aeval x (rowPoly n) -
            Polynomial.aeval x (recipStirlingPoly (n + 1)) * eulerGompertzFn x) /
          x ^ (n + 1) := by
  sorry

theorem gould_gompertz_bell_identity (n : ℕ) :
    (gould n : ℝ) - (bell (n + 1) : ℝ) * gompertzConst =
      -∫ t : ℝ in Set.Ioi (0 : ℝ),
        Real.exp (-t) * Polynomial.aeval (-t) (touchardPoly (n + 1)) / (1 + t) := by
  sorry

noncomputable def padicGompertzPoly (p : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range p, Polynomial.C ((-1 : ℤ) ^ j * (Nat.factorial j : ℤ)) * Polynomial.X ^ j

def altFactSum (p : ℕ) : ℤ :=
  ∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * (Nat.factorial j : ℤ)

def gouldTail (p n : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc 1 (p - 1), (-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ)

def IsModPeriod (f : ℕ → ℕ) (p L : ℕ) : Prop :=
  1 ≤ L ∧ ∀ n : ℕ, f (n + L) % p = f n % p

def IsMinModPeriod (f : ℕ → ℕ) (p L : ℕ) : Prop :=
  IsModPeriod f p L ∧ ∀ M : ℕ, IsModPeriod f p M → L ∣ M

theorem rowPoly_mod_prime_gompertz {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    ∀ k : ℕ, (p : ℤ) ∣ Polynomial.coeff
      (rowPoly n -
        (padicGompertzPoly p * recipStirlingPoly (n + 1) -
          ∑ m ∈ Finset.Icc 1 (p - 1),
            Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ)) *
              Polynomial.X ^ (n + p - m))) k := by
  sorry

theorem revRowPoly_touchard_congruence {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    ∀ k : ℕ, (p : ℤ) ∣ Polynomial.coeff
      (revRowPoly (n + p) -
        (revRowPoly (n + 1) + Polynomial.X ^ p * revRowPoly n +
          ∑ m ∈ Finset.Icc 1 (p - 1),
            Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ)) *
              Polynomial.X ^ m)) k := by
  sorry

theorem T_prime_row_congruence {p : ℕ} (hp : Nat.Prime p) :
    T p 0 = 1 ∧ T p p = 0 ∧ p ∣ T p (p - 1) ∧
      ∀ k : ℕ, 1 ≤ k → k + 2 ≤ p →
        (p : ℤ) ∣ (T p k : ℤ) - (-1 : ℤ) ^ k * (Nat.factorial k : ℤ) := by
  sorry

theorem revRowPoly_double_touchard_congruence {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    ∀ k : ℕ, (p : ℤ) ∣ Polynomial.coeff
      (revRowPoly (n + 2 * p - 1) - 2 * revRowPoly (n + p) -
        Polynomial.X ^ p * revRowPoly (n + p - 1) +
        revRowPoly (n + 1) + Polynomial.X ^ p * revRowPoly n) k := by
  sorry

theorem gould_mod_prime_decomposition {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    (p : ℤ) ∣ (gould n : ℤ) - (altFactSum p * (bell (n + 1) : ℤ) - gouldTail p n) := by
  sorry

theorem gould_min_period_dichotomy {p : ℕ} (hp : Nat.Prime p) :
    ((p : ℤ) ∣ altFactSum p → IsMinModPeriod gould p (p - 1)) ∧
      (¬ ((p : ℤ) ∣ altFactSum p) →
        ∃ LB : ℕ, IsMinModPeriod bell p LB ∧ LB ∣ (p ^ p - 1) / (p - 1) ∧
          Nat.Coprime (p - 1) LB ∧ IsMinModPeriod gould p ((p - 1) * LB)) := by
  sorry

theorem gould_pure_period_prime_self_pow {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    gould (n + (p ^ p - 1)) % p = gould n % p := by
  sorry

theorem gould_not_bell_periodic_of_odd_prime {p : ℕ} (hp : Nat.Prime p) (hodd : p ≠ 2) :
    ¬ IsModPeriod gould p ((p ^ p - 1) / (p - 1)) := by
  sorry

theorem gould_period_collapse_examples :
    IsMinModPeriod gould 2 1 ∧
      IsMinModPeriod gould 3 26 ∧
      IsMinModPeriod gould 5 4 ∧
      IsMinModPeriod gould 13 12 ∧
      IsMinModPeriod gould 37 36 := by
  sorry

theorem oeis_a163940 :
    (∃ U : ℕ → ℕ → ℕ, IsMeijerTriangle U) ∧
      ∀ U : ℕ → ℕ → ℕ, IsMeijerTriangle U →
        (∀ n k : ℕ, k ≤ n →
          (U n k : ℤ) = (Nat.stirlingSecond n (n - k) : ℤ) +
            ((n - k : ℕ) : ℤ) * ∑ j ∈ Finset.range k,
              (-1 : ℤ) ^ j * (Nat.stirlingSecond n (n + 1 + j - k) : ℤ) *
                (Nat.factorial j : ℤ)) ∧
        (∀ n : ℕ, 1 ≤ n →
          (∑ k ∈ Finset.range (n + 1), Polynomial.C (U n k : ℤ) * Polynomial.X ^ k) =
            Polynomial.C (n : ℤ) * Polynomial.X ^ (n - 1) +
              ∑ k ∈ Finset.Icc 1 (n - 1),
                Polynomial.C (Nat.choose n (k + 1) : ℤ) * Polynomial.X ^ (n - k - 1) *
                  (∑ j ∈ Finset.range (k + 1),
                    Polynomial.C (U k j : ℤ) * Polynomial.X ^ j)) ∧
        (∀ n : ℕ, ∀ z : ℂ,
          Polynomial.aeval z
            (∑ k ∈ Finset.range (n + 1), Polynomial.C (U n k : ℤ) * Polynomial.X ^ k) = 0 →
            z.im = 0) := by
  sorry

end OeisA163940

end
