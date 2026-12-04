module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.FieldTheory.Separable
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Polynomial

/-!
# Real-Rootedness, Touchard-Bell Interlacing, and Euler-Gompertz Periodicity for OEIS A163940

Let `{T(n, k)}_{0 ≤ k ≤ n}` be the integer triangle OEIS A163940 introduced by Johannes W. Meijer
(Aug. 13, 2009) from the divergent Euler-Gompertz factorial series
`∑_{k ≥ 1} (-1)^(k + 1) k^m k! x^k` and defined by its right-hand column ordinary generating
functions `Gf(1, z) = 1` and
`Gf(p, z) = ((1 - (p - 1) z)^2 * ∏_{k = 1}^{p - 2} (1 - k z))⁻¹` for `p ≥ 2`, with row polynomials
`R_n(x) = ∑_{k = 0}^n T(n, k) x^k`, reversed row polynomials `Q_n(y) = ∑_{m = 0}^n T(n, n - m) y^m`,
and row sums `g_n = R_n(1)` equal to the Gould numbers (OEIS A040027). We give a complete,
unconditional proof of all three conjectures posed by Peter Bala (Jul. 23, 2013) on OEIS A163940
together with the combinatorial, root-geometric, Archimedean, and modulo-`p` arithmetic theory:

1. **Canonical column generating functions and singleton-last-block partitions**: Existence and
   uniqueness of the triangle satisfying Meijer's column generating-function identities, explicit
   Stirling convolution and boundary formulas, and a bijective proof that `T(n, k)` enumerates the
   set partitions of `{1, ..., n + 1}` into `n - k + 1` blocks whose block of largest minimum
   element is a singleton (refining Bala's Dec. 17, 2014 interpretation of `g_n`).
2. **Bala's explicit Stirling-factorial formula and binomial row recurrence**: Proofs of
   `T(n, k) = S(n, n - k) + (n - k) ∑_{j = 0}^{k - 1} (-1)^j S(n, n + 1 + j - k) j!`, its compact
   form `∑_{j = 0}^k (-1)^j j! S(n + 1, n + 1 + j - k)`, the coupled differential recurrences,
   `R_n(x) = n x^(n - 1) + ∑_{k = 1}^{n - 1} C(n, k + 1) x^(n - k - 1) R_k(x)` (`n ≥ 1`), and
   the Dragovich-Misic inverse binomial identity.
3. **Bala's real-rootedness conjecture, two-sided Touchard-Bell sandwich, and ultra-log-concavity**:
   An elementary intermediate-value induction on the one-parameter Pascal pencil
   `P_s(N, r)(y) = ∑_{j = 0}^r C(r, j) (A_{N - r + j}(y) + s B_{N - r + j}(y))` (`s ≥ 0`) proves
   that every `R_n(x)` (`n ≥ 1`) has `n - 1` simple strictly negative real zeros (so all complex
   zeros of `R_n` are real for every `n ≥ 0`), strictly interlacing `R_{n + 1}(x)`. Connectedness
   root counting for `s > 0` combined with a Rolle-Laguerre sign identity establishes the strict
   two-sided interlacing `b*_{n + 1, i} < b*_{n, i} < r_{n, i} < b*_{n + 1, i + 1} < 0` (`n ≥ 2`)
   against the reciprocal Touchard-Stirling polynomials, along with Newton's strict
   ultra-log-concavity and unimodality of every row.
4. **Archimedean Laguerre-Cauchy and Borel-Euler-Gompertz identities**: Exact improper-integral
   representations expressing `Q_n(y)`, `x R_n(x) - ST_n(x) F(x)`, the iterated Euler operator
   `(x d/dx)^(n + 1) F(x)` on `F(x) = ∫_{t > 0} x e^(-t) / (1 + x t) dt`, and the Gould-Bell
   linear form `g_n - B_{n + 1} δ` for Gompertz's constant `δ = F(1)` (OEIS A073003).
5. **Modulo-`p` Euler-Gompertz-Touchard congruences and Gould minimal-period dichotomy**: Universal
   polynomial avatar `R_n(x) ≡ F_p(x) ST_n(x) - ∑_{m = 1}^{p - 1} (-1)^(p - m) m^n (p - m)!
   x^(n + p - m) (mod p)`, inhomogeneous and homogeneous Touchard congruences for `Q_{n + p}`,
   closed prime-row factorial residues `T(p, k) ≡ (-1)^k k! (mod p)` (`1 ≤ k ≤ p - 2`), the
   decomposition `g_n ≡ δ_p B_{n + 1} - c_p(n) (mod p)` with `δ_p = ∑_{j = 0}^{p - 1} (-1)^j j!`,
   pure `(p^p - 1)`-periodicity from `n = 0`, and the exact minimal-period collapse dichotomy
   `per_p(g) = p - 1` if `p ∣ δ_p` (`p = 2, 5, 13, 37`, periods `1, 4, 12, 36`) versus
   `per_p(g) = (p - 1) per_p(B)` if `¬ (p ∣ δ_p)` (giving `per_3(g) = 26` and refuting the Bell
   period `(p^p - 1) / (p - 1)` for every odd prime `p`).
-/

@[expose] public section

namespace OeisA163940

/-! ## Section 1: Column generating functions, triangle recurrence, and set partitions -/

/-- Denominator `1` (for `p ≤ 1`) or `(1 - (p - 1) X)^2 ∏_{k = 1}^{p - 2} (1 - k X)` (for `p ≥ 2`)
of the `p`-th right-hand column ordinary generating function of OEIS A163940. -/
noncomputable def colDenom (p : ℕ) : PowerSeries ℤ :=
  if p ≤ 1 then 1
  else
    (1 - PowerSeries.C ((p - 1 : ℕ) : ℤ) * PowerSeries.X) ^ 2 *
      ∏ k ∈ Finset.Icc 1 (p - 2), (1 - PowerSeries.C (k : ℤ) * PowerSeries.X)

/-- Verbatim specification of the OEIS A163940 triangle by support `0 ≤ k ≤ n` and Meijer's
right-hand column generating functions `Gf(p, X) * colDenom p = 1` for all `p ≥ 1`. -/
def IsMeijerTriangle (U : ℕ → ℕ → ℕ) : Prop :=
  (∀ n k : ℕ, n < k → U n k = 0) ∧
    ∀ p : ℕ, 1 ≤ p →
      PowerSeries.mk (fun r => (U (p - 1 + r) r : ℤ)) * colDenom p = 1

/-- Reversed OEIS A163940 array `revT n m = T(n, n - m)` satisfying
`revT (n + 1) (m + 1) = (m + 1) * revT n (m + 1) + S(n + 1, m + 1)`. -/
def revT : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => (m + 1) * revT n (m + 1) + Nat.stirlingSecond (n + 1) (m + 1)

/-- The OEIS A163940 triangle `T(n, k)` for `0 ≤ k ≤ n`, extended by `0` for `k > n`. -/
def T (n k : ℕ) : ℕ :=
  if k ≤ n then revT n (n - k) else 0

/-- The Gould numbers `g_n = ∑_{k = 0}^n T(n, k)` (OEIS A040027), row sums of `T`. -/
def gould (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), T n k

/-- The Bell numbers `B_n = ∑_{m = 0}^n S(n, m)` (OEIS A000110). -/
def bell (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), Nat.stirlingSecond n m

/-- Predicate that a finite set partition `P` of a set of natural numbers has a singleton last
block when blocks are ordered by their least elements, i.e., some singleton block `B ∈ P.parts`
has its element greater than or equal to at least one element of every block `C ∈ P.parts`. -/
def HasSingletonLastBlock {s : Finset ℕ} (P : Finpartition s) : Prop :=
  ∃ B ∈ P.parts, B.card = 1 ∧ ∀ C ∈ P.parts, ∀ b ∈ B, ∃ c ∈ C, c ≤ b

instance instDecidableHasSingletonLastBlock {s : Finset ℕ} :
    DecidablePred (@HasSingletonLastBlock s) :=
  fun P => inferInstanceAs
    (Decidable (∃ B ∈ P.parts, B.card = 1 ∧ ∀ C ∈ P.parts, ∀ b ∈ B, ∃ c ∈ C, c ≤ b))

private theorem revT_eq_zero_of_lt : ∀ {n m : ℕ}, n < m → revT n m = 0
  | 0, _ + 1, _ => rfl
  | n + 1, m + 1, h => by
    have h1 : n < m + 1 := by omega
    rw [revT, revT_eq_zero_of_lt h1, Nat.stirlingSecond_eq_zero_of_lt h, mul_zero, add_zero]

private theorem revT_self : ∀ n : ℕ, revT n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [revT, revT_eq_zero_of_lt (Nat.lt_succ_self n), Nat.stirlingSecond_self, mul_zero, zero_add]

private theorem revT_one : ∀ n : ℕ, 1 ≤ n → revT n 1 = n
  | 0, h => absurd h (by omega)
  | 1, _ => rfl
  | n + 2, _ => by
    rw [revT, revT_one (n + 1) (by omega), Nat.stirlingSecond_one_right]
    omega

private theorem stirlingSecond_two : ∀ n : ℕ, 1 ≤ n → Nat.stirlingSecond n 2 = 2 ^ (n - 1) - 1
  | 0, h => absurd h (by omega)
  | 1, _ => rfl
  | n + 2, _ => by
    rw [Nat.stirlingSecond_succ_succ, stirlingSecond_two (n + 1) (by omega),
      Nat.stirlingSecond_one_right]
    have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    change 2 * (2 ^ n - 1) + 1 = 2 ^ (n + 1) - 1
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

private theorem revT_two : ∀ n : ℕ, 2 ≤ n → revT n 2 = (n - 2) * 2 ^ (n - 1) + 1
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => rfl
  | n + 3, _ => by
    rw [revT, revT_two (n + 2) (by omega), stirlingSecond_two (n + 3) (by omega)]
    have hp : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by omega)
    change 2 * (n * 2 ^ (n + 1) + 1) + (2 ^ (n + 2) - 1) = (n + 1) * 2 ^ (n + 2) + 1
    have h2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    have h3 : 2 * (n * 2 ^ (n + 1) + 1) = 2 * n * 2 ^ (n + 1) + 2 := by ring
    have h4 : (n + 1) * 2 ^ (n + 2) = 2 * n * 2 ^ (n + 1) + 2 * 2 ^ (n + 1) := by ring
    omega

private theorem revT_sub_one : ∀ m : ℕ, 1 ≤ m → 2 * revT (m + 1) m = m * (m + 3)
  | 0, h => absurd h (by omega)
  | 1, _ => rfl
  | m + 2, _ => by
    have hrec : revT (m + 3) (m + 2) =
        (m + 2) * revT (m + 2) (m + 2) + Nat.stirlingSecond (m + 3) (m + 2) := rfl
    rw [revT_self, mul_one, Nat.stirlingSecond_succ_self_left, Nat.choose_two_right] at hrec
    change revT (m + 3) (m + 2) = (m + 2) + (m + 3) * (m + 2) / 2 at hrec
    have hc : 2 * ((m + 3) * (m + 2) / 2) = (m + 3) * (m + 2) := by
      refine Nat.mul_div_cancel' ?_
      rcases Nat.even_or_odd (m + 2) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨(m + 3) * t, by rw [ht]; ring⟩
      · exact ⟨(t + 1) * (m + 2), by
          have h3 : m + 3 = 2 * (t + 1) := by omega
          rw [h3]; ring⟩
    rw [hrec, mul_add, hc]
    ring

private theorem revT_pos : ∀ {n m : ℕ}, 1 ≤ m → m ≤ n → 0 < revT n m
  | 0, _, hm, hmn => absurd (le_trans hm hmn) (by omega)
  | n + 1, m + 1, _, hmn => by
    rcases eq_or_lt_of_le hmn with heq | hlt
    · rw [heq, revT_self]; omega
    · have hp : 0 < revT n (m + 1) := revT_pos (by omega) (by omega)
      rw [revT]
      exact Nat.add_pos_left (Nat.mul_pos (by omega) hp) _

private theorem mul_one_sub_C_X (f : PowerSeries ℤ) (a : ℤ) (r : ℕ) :
    PowerSeries.coeff r (f * (1 - PowerSeries.C a * PowerSeries.X)) =
      if r = 0 then PowerSeries.coeff 0 f
      else PowerSeries.coeff r f - a * PowerSeries.coeff (r - 1) f := by
  rw [mul_sub, map_sub, mul_one]
  have hcomm : f * (PowerSeries.C a * PowerSeries.X) = PowerSeries.C a * f * PowerSeries.X := by
    ring
  rw [hcomm]
  rcases r with _ | r
  · simp [PowerSeries.coeff_zero_mul_X]
  · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]; simp

private theorem stirling_col_ogf : ∀ m : ℕ, 1 ≤ m →
    PowerSeries.mk (fun r => (Nat.stirlingSecond (m + r) m : ℤ)) *
      (∏ k ∈ Finset.Icc 1 m, (1 - PowerSeries.C (k : ℤ) * PowerSeries.X)) = 1
  | 0, hm => absurd hm (by omega)
  | 1, _ => by
    have hI : Finset.Icc 1 1 = {1} := by ext k; simp
    rw [hI, Finset.prod_singleton]
    ext r
    rw [mul_one_sub_C_X]
    rcases r with _ | r
    · simp [Nat.stirlingSecond_self]
    · simp [show 1 + (r + 1) = r + 1 + 1 by omega, show 1 + r = r + 1 by omega,
        Nat.stirlingSecond_one_right]
  | m + 2, _ => by
    have ih := stirling_col_ogf (m + 1) (by omega)
    have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
    rw [hsplit, Finset.prod_insert hnot, ← mul_assoc]
    have hstep :
        PowerSeries.mk (fun r => (Nat.stirlingSecond (m + 2 + r) (m + 2) : ℤ)) *
          (1 - PowerSeries.C ((m + 2 : ℕ) : ℤ) * PowerSeries.X) =
        PowerSeries.mk (fun r => (Nat.stirlingSecond (m + 1 + r) (m + 1) : ℤ)) := by
      ext r
      rw [mul_one_sub_C_X]
      rcases r with _ | r
      · simp [Nat.stirlingSecond_self]
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_mk]
        have hs : Nat.stirlingSecond (m + 2 + (r + 1)) (m + 2) =
            (m + 2) * Nat.stirlingSecond (m + 2 + r) (m + 2) +
              Nat.stirlingSecond (m + 2 + r) (m + 1) := by
          rw [show m + 2 + (r + 1) = (m + 2 + r) + 1 by omega]
          exact Nat.stirlingSecond_succ_succ (m + 2 + r) (m + 1)
        rw [hs, show m + 1 + (r + 1) = m + 2 + r by omega]
        push_cast
        ring
    rw [hstep, ih]

private theorem colDenom_eq_of_ge_two {m : ℕ} (hm : 1 ≤ m) :
    colDenom (m + 1) =
      (1 - PowerSeries.C (m : ℤ) * PowerSeries.X) *
        ∏ k ∈ Finset.Icc 1 m, (1 - PowerSeries.C (k : ℤ) * PowerSeries.X) := by
  unfold colDenom
  rw [if_neg (by omega)]
  simp only [Nat.add_sub_cancel]
  have hsub : m + 1 - 2 = m - 1 := by omega
  rw [hsub]
  have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
  rw [hsplit, Finset.prod_insert hnot]
  ring

/-- The triangle `T` satisfies Meijer's verbatim right-hand column generating-function identity
for every column `p ≥ 1`. -/
theorem isMeijerTriangle_T : IsMeijerTriangle T := by
  refine ⟨fun n k hnk => ?_, fun p hp => ?_⟩
  · unfold T; exact if_neg (by omega)
  · rcases eq_or_lt_of_le hp with rfl | hgt
    · have hc1 : colDenom 1 = 1 := by unfold colDenom; simp
      rw [hc1, mul_one]
      ext r
      rcases r with _ | r
      · simp [T, revT]
      · simp [T, revT]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = m + 1 := ⟨p - 1, by omega⟩
      have hm : 1 ≤ m := by omega
      rw [colDenom_eq_of_ge_two hm, ← mul_assoc]
      simp only [Nat.add_sub_cancel]
      have hstep :
          PowerSeries.mk (fun r => (T (m + r) r : ℤ)) *
            (1 - PowerSeries.C (m : ℤ) * PowerSeries.X) =
          PowerSeries.mk (fun r => (Nat.stirlingSecond (m + r) m : ℤ)) := by
        ext r
        rw [mul_one_sub_C_X]
        rcases r with _ | r
        · simp [T, revT_self, Nat.stirlingSecond_self]
        · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_mk,
            T, show r + 1 ≤ m + (r + 1) by omega, show r ≤ m + r by omega, ↓reduceIte]
          obtain ⟨q, rfl⟩ : ∃ q : ℕ, m = q + 1 := ⟨m - 1, by omega⟩
          have hr : revT (q + 1 + (r + 1)) (q + 1) =
              (q + 1) * revT (q + 1 + r) (q + 1) +
                Nat.stirlingSecond (q + 1 + (r + 1)) (q + 1) := by
            rw [show q + 1 + (r + 1) = (q + 1 + r) + 1 by omega]
            rfl
          rw [hr]
          push_cast
          ring
      rw [hstep, stirling_col_ogf m hm]

/-- Any triangle satisfying Meijer's right-hand column generating functions equals `T`. -/
theorem eq_T_of_isMeijerTriangle {U : ℕ → ℕ → ℕ} (hU : IsMeijerTriangle U) (n k : ℕ) :
    U n k = T n k := by
  by_cases hkn : k ≤ n
  · set p := n - k + 1
    have hp : 1 ≤ p := by omega
    have hUeq := hU.2 p hp
    have hTeq := isMeijerTriangle_T.2 p hp
    have hcd : PowerSeries.constantCoeff (colDenom p) = 1 := by
      unfold colDenom
      split_ifs
      · simp
      · simp [map_prod]
    have hmul :
        (PowerSeries.mk (fun r => (U (p - 1 + r) r : ℤ)) -
            PowerSeries.mk (fun r => (T (p - 1 + r) r : ℤ))) * colDenom p = 0 := by
      rw [sub_mul, hUeq, hTeq, sub_self]
    have hzero : ∀ r : ℕ,
        PowerSeries.coeff r
          (PowerSeries.mk (fun j => (U (p - 1 + j) j : ℤ)) -
            PowerSeries.mk (fun j => (T (p - 1 + j) j : ℤ))) = 0 := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        have hc := congr_arg (PowerSeries.coeff r) hmul
        rw [map_zero, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
        rw [Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
          hcd, mul_one] at hc
        have hsum : ∑ j ∈ Finset.range r,
            PowerSeries.coeff j
              (PowerSeries.mk (fun i => (U (p - 1 + i) i : ℤ)) -
                PowerSeries.mk (fun i => (T (p - 1 + i) i : ℤ))) *
              PowerSeries.coeff (r - j) (colDenom p) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [ih j (Finset.mem_range.mp hj), zero_mul]
        rw [hsum, zero_add] at hc
        exact hc
    have hk := hzero k
    simp only [map_sub, PowerSeries.coeff_mk, sub_eq_zero] at hk
    have hidx : p - 1 + k = n := by omega
    rw [hidx] at hk
    exact Int.ofNat.inj hk
  · rw [hU.1 n k (by omega), isMeijerTriangle_T.1 n k (by omega)]

/-- Existence and uniqueness of the OEIS A163940 triangle from Meijer's column generating
functions. -/
theorem existsUnique_isMeijerTriangle : ∃! U : ℕ → ℕ → ℕ, IsMeijerTriangle U :=
  ⟨T, isMeijerTriangle_T,
    fun _ hU => funext fun n => funext fun k => eq_T_of_isMeijerTriangle hU n k⟩

private theorem revT_conv : ∀ n m : ℕ, m ≤ n →
    revT n m = ∑ r ∈ Finset.range (n - m + 1), m ^ r * Nat.stirlingSecond (n - r) m
  | 0, m, hm => by
    obtain rfl : m = 0 := by omega
    simp [revT]
  | n + 1, 0, _ => by
    rw [revT]
    symm
    refine Finset.sum_eq_zero fun r hr => ?_
    rcases r with _ | r
    · simp
    · simp [zero_pow (Nat.succ_ne_zero r)]
  | n + 1, m + 1, hmn => by
    rcases eq_or_lt_of_le hmn with heq | hlt
    · rw [heq]; simp [revT_self, Nat.stirlingSecond_self]
    · have ih := revT_conv n (m + 1) (by omega)
      have hlen : n + 1 - (m + 1) + 1 = (n - (m + 1) + 1) + 1 := by omega
      have hrv : revT (n + 1) (m + 1) =
          (m + 1) * revT n (m + 1) + Nat.stirlingSecond (n + 1) (m + 1) := rfl
      rw [hlen, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, hrv, ih,
        Finset.mul_sum]
      refine congr_arg (· + Nat.stirlingSecond (n + 1) (m + 1)) ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show n + 1 - (r + 1) = n - r by omega, ← mul_assoc, ← pow_succ']

/-- Direct Stirling-convolution representation of `T(n, k)` arising from expanding the geometric
factor `(1 - (n - k) X)⁻¹` in Meijer's column generating function. -/
theorem T_conv_stirlingSecond {n k : ℕ} (hk : k ≤ n) :
    T n k = ∑ r ∈ Finset.range (k + 1), (n - k) ^ r * Nat.stirlingSecond (n - r) (n - k) := by
  unfold T
  rw [if_pos hk, revT_conv n (n - k) (Nat.sub_le n k), show n - (n - k) = k by omega]

/-- Exact boundary formulas (columns `k = 0, 1`, diagonals `k = n, n - 1, n - 2`) and strict
positivity of all interior entries `T(n, k)` with `0 ≤ k < n`. -/
theorem T_boundary_and_pos :
    (∀ n : ℕ, T n 0 = 1) ∧
      (∀ n : ℕ, 1 ≤ n → T n n = 0) ∧
      (∀ n : ℕ, 1 ≤ n → T n (n - 1) = n) ∧
      (∀ n : ℕ, 2 ≤ n → T n (n - 2) = (n - 2) * 2 ^ (n - 1) + 1) ∧
      (∀ n : ℕ, 1 ≤ n → 2 * T n 1 = (n - 1) * (n + 2)) ∧
      (∀ n k : ℕ, k < n → 0 < T n k) := by
  refine ⟨fun n => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_,
    fun n k hkn => ?_⟩
  · simp [T, revT_self]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    simp [T, revT]
  · simp [T, show n - (n - 1) = 1 by omega, revT_one n hn]
  · simp [T, show n - 2 ≤ n by omega, show n - (n - 2) = 2 by omega, revT_two n hn]
  · rcases eq_or_lt_of_le hn with rfl | hgt
    · simp [T, revT]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : 1 ≤ m := by omega
      simp only [T, show 1 ≤ m + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      exact revT_sub_one m hm
  · unfold T
    rw [if_pos (by omega)]
    exact revT_pos (by omega) (by omega)

/-- Exact verification of rows `0 ≤ n ≤ 5` of OEIS A163940 (21 entries) and initial Gould row
sums `g_0, ..., g_5 = 1, 1, 3, 9, 31, 121`. -/
theorem T_initial_rows :
    T 0 0 = 1 ∧
      T 1 0 = 1 ∧ T 1 1 = 0 ∧
      T 2 0 = 1 ∧ T 2 1 = 2 ∧ T 2 2 = 0 ∧
      T 3 0 = 1 ∧ T 3 1 = 5 ∧ T 3 2 = 3 ∧ T 3 3 = 0 ∧
      T 4 0 = 1 ∧ T 4 1 = 9 ∧ T 4 2 = 17 ∧ T 4 3 = 4 ∧ T 4 4 = 0 ∧
      T 5 0 = 1 ∧ T 5 1 = 14 ∧ T 5 2 = 52 ∧ T 5 3 = 49 ∧ T 5 4 = 5 ∧ T 5 5 = 0 ∧
      gould 0 = 1 ∧ gould 1 = 1 ∧ gould 2 = 3 ∧ gould 3 = 9 ∧ gould 4 = 31 ∧ gould 5 = 121 := by
  norm_num [gould, Finset.sum_range_succ, T, revT, Nat.stirlingSecond]

private theorem finpartition_mem_part {s : Finset ℕ} (P : Finpartition s) {x : ℕ} (hx : x ∈ s) :
    ∃ B ∈ P.parts, x ∈ B := by
  rw [← P.sup_parts, Finset.mem_sup] at hx
  rcases hx with ⟨B, hB, hxB⟩
  exact ⟨B, hB, hxB⟩

private theorem finpartition_part_eq {s : Finset ℕ} (P : Finpartition s) {B C : Finset ℕ}
    (hB : B ∈ P.parts) (hC : C ∈ P.parts) {x : ℕ} (hxB : x ∈ B) (hxC : x ∈ C) : B = C := by
  by_contra hne
  have hd : Disjoint B C := P.disjoint hB hC hne
  exact Finset.disjoint_left.mp hd hxB hxC

private theorem finpartition_part_subset {s : Finset ℕ} (P : Finpartition s) {B : Finset ℕ}
    (hB : B ∈ P.parts) : B ⊆ s := by
  rw [← P.sup_parts]
  exact Finset.le_sup (f := id) hB

private theorem finpartition_part_nonempty {s : Finset ℕ} (P : Finpartition s) {B : Finset ℕ}
    (hB : B ∈ P.parts) : B.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun he => P.bot_notMem (by rwa [he] at hB)

private theorem make_finpartition {s : Finset ℕ} (parts : Finset (Finset ℕ))
    (hne : ∀ B ∈ parts, B.Nonempty)
    (hcov : ∀ x : ℕ, x ∈ s ↔ ∃ B ∈ parts, x ∈ B)
    (hdisj : ∀ B ∈ parts, ∀ C ∈ parts, B ≠ C → Disjoint B C) :
    ∃ P : Finpartition s, P.parts = parts := by
  have hsup : parts.sup id = s := by
    ext x
    rw [Finset.mem_sup, hcov]
    simp
  have hind : parts.SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B hB C hC hBC
    exact hdisj B hB C hC hBC
  have hbot : (⊥ : Finset ℕ) ∉ parts := fun h =>
    (Finset.nonempty_iff_ne_empty.mp (hne ∅ h)) rfl
  exact ⟨⟨parts, hind, hsup, hbot⟩, rfl⟩

private def insertSingletonPart {n : ℕ} (Q : Finpartition (Finset.Icc 1 n)) :
    Finpartition (Finset.Icc 1 (n + 1)) where
  parts := insert {n + 1} Q.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B hB C hC hBC
    rw [Finset.mem_coe, Finset.mem_insert] at hB hC
    rcases hB with rfl | hB <;> rcases hC with rfl | hC
    · exact absurd rfl hBC
    · refine Finset.disjoint_singleton_left.mpr fun h => ?_
      have hs := Finset.mem_Icc.mp (finpartition_part_subset Q hC h)
      omega
    · refine Finset.disjoint_singleton_right.mpr fun h => ?_
      have hs := Finset.mem_Icc.mp (finpartition_part_subset Q hB h)
      omega
    · exact Q.disjoint hB hC hBC
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_insert, id_eq, Finset.mem_Icc]
    constructor
    · rintro ⟨B, rfl | hB, hx⟩
      · simp only [Finset.mem_singleton] at hx; omega
      · have hs := Finset.mem_Icc.mp (finpartition_part_subset Q hB hx); omega
    · intro hx
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact ⟨{n + 1}, Or.inl rfl, Finset.mem_singleton_self _⟩
      · obtain ⟨B, hB, hxB⟩ := finpartition_mem_part Q (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)
        exact ⟨B, Or.inr hB, hxB⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, not_or]
    exact ⟨(Finset.singleton_nonempty _).ne_empty.symm, Q.bot_notMem⟩

private def insertIntoPart {n : ℕ} (Q : Finpartition (Finset.Icc 1 n)) (C : Finset ℕ) :
    Finpartition (Finset.Icc 1 (n + 1)) :=
  if hC : C ∈ Q.parts then
    { parts := insert (insert (n + 1) C) (Q.parts.erase C)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hAB
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hA hB
        have hnotQ : ∀ D ∈ Q.parts, n + 1 ∉ D := fun D hD h => by
          have := Finset.mem_Icc.mp (finpartition_part_subset Q hD h); omega
        rcases hA with rfl | ⟨hAC, hAQ⟩ <;> rcases hB with rfl | ⟨hBC, hBQ⟩
        · exact absurd rfl hAB
        · exact Finset.disjoint_insert_left.mpr ⟨hnotQ B hBQ, Q.disjoint hC hBQ hBC.symm⟩
        · exact Finset.disjoint_insert_right.mpr ⟨hnotQ A hAQ, Q.disjoint hAQ hC hAC⟩
        · exact Q.disjoint hAQ hBQ hAB
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_erase, id_eq, Finset.mem_Icc]
        constructor
        · rintro ⟨A, rfl | ⟨_, hAQ⟩, hx⟩
          · simp only [Finset.mem_insert] at hx
            rcases hx with rfl | hxC
            · omega
            · have := Finset.mem_Icc.mp (finpartition_part_subset Q hC hxC); omega
          · have := Finset.mem_Icc.mp (finpartition_part_subset Q hAQ hx); omega
        · intro hx
          rcases eq_or_lt_of_le hx.2 with rfl | hlt
          · exact ⟨insert (n + 1) C, Or.inl rfl, Finset.mem_insert_self _ _⟩
          · obtain ⟨A, hAQ, hxA⟩ :=
              finpartition_mem_part Q (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)
            by_cases hAC : A = C
            · subst hAC
              exact ⟨insert (n + 1) A, Or.inl rfl, Finset.mem_insert_of_mem hxA⟩
            · exact ⟨A, Or.inr ⟨hAC, hAQ⟩, hxA⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨(Finset.insert_nonempty _ _).ne_empty.symm, fun _ h => Q.bot_notMem h⟩ }
  else insertSingletonPart Q

private def restrictPart {n : ℕ} (P : Finpartition (Finset.Icc 1 (n + 1))) :
    Finpartition (Finset.Icc 1 n) where
  parts := (P.parts.image (fun B => B.erase (n + 1))).erase ∅
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_image] at hA hB
    rcases hA with ⟨_, A', hA', rfl⟩
    rcases hB with ⟨_, B', hB', rfl⟩
    have hne : A' ≠ B' := fun h => hAB (h ▸ rfl)
    exact (P.disjoint hA' hB' hne).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_erase, Finset.mem_image, id_eq, Finset.mem_Icc]
    constructor
    · rintro ⟨A, ⟨_, A', hA', rfl⟩, hx⟩
      simp only [Finset.mem_erase] at hx
      have := Finset.mem_Icc.mp (finpartition_part_subset P hA' hx.2)
      omega
    · intro hx
      obtain ⟨A', hA', hxA'⟩ :=
        finpartition_mem_part P (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)
      have hxne : x ≠ n + 1 := by omega
      have hmem : x ∈ A'.erase (n + 1) := Finset.mem_erase.mpr ⟨hxne, hxA'⟩
      exact ⟨A'.erase (n + 1), ⟨Finset.Nonempty.ne_empty ⟨x, hmem⟩,
        ⟨A', hA', rfl⟩⟩, hmem⟩
  bot_notMem := Finset.notMem_erase _ _

private theorem singleton_notMem_parts {n : ℕ} (Q : Finpartition (Finset.Icc 1 n)) :
    {n + 1} ∉ Q.parts := fun h => by
  have := Finset.mem_Icc.mp (finpartition_part_subset Q h (Finset.mem_singleton_self _))
  omega

private theorem insertPart_notMem_erase {n : ℕ} (Q : Finpartition (Finset.Icc 1 n))
    {C : Finset ℕ} : insert (n + 1) C ∉ Q.parts.erase C := fun h => by
  have hQ := (Finset.mem_erase.mp h).2
  have := Finset.mem_Icc.mp (finpartition_part_subset Q hQ (Finset.mem_insert_self _ _))
  omega

private theorem erase_top_of_mem_Q {n : ℕ} (Q : Finpartition (Finset.Icc 1 n))
    {D : Finset ℕ} (hD : D ∈ Q.parts) : D.erase (n + 1) = D :=
  Finset.erase_eq_of_notMem fun h => by
    have := Finset.mem_Icc.mp (finpartition_part_subset Q hD h); omega

private theorem restrict_insertSingleton {n : ℕ} (Q : Finpartition (Finset.Icc 1 n)) :
    restrictPart (insertSingletonPart Q) = Q := by
  ext D
  simp only [restrictPart, insertSingletonPart, Finset.mem_erase, Finset.mem_image,
    Finset.mem_insert]
  constructor
  · rintro ⟨hne, B, rfl | hB, rfl⟩
    · simp at hne
    · rwa [erase_top_of_mem_Q Q hB]
  · intro hD
    refine ⟨(finpartition_part_nonempty Q hD).ne_empty, D, Or.inr hD, erase_top_of_mem_Q Q hD⟩

private theorem insertSingleton_restrict {n : ℕ} (P : Finpartition (Finset.Icc 1 (n + 1)))
    (hs : {n + 1} ∈ P.parts) : insertSingletonPart (restrictPart P) = P := by
  ext D
  simp only [insertSingletonPart, restrictPart, Finset.mem_insert, Finset.mem_erase,
    Finset.mem_image]
  constructor
  · rintro (rfl | ⟨hne, B, hB, rfl⟩)
    · exact hs
    · by_cases htop : n + 1 ∈ B
      · have hBs : B = {n + 1} :=
          finpartition_part_eq P hB hs htop (Finset.mem_singleton_self _)
        subst hBs; simp at hne
      · rwa [Finset.erase_eq_of_notMem htop]
  · intro hD
    by_cases hDs : D = {n + 1}
    · exact Or.inl hDs
    · have hnot : n + 1 ∉ D := fun h =>
        hDs (finpartition_part_eq P hD hs h (Finset.mem_singleton_self _))
      exact Or.inr ⟨(finpartition_part_nonempty P hD).ne_empty, D, hD,
        Finset.erase_eq_of_notMem hnot⟩

private theorem restrict_insertInto {n : ℕ} (Q : Finpartition (Finset.Icc 1 n))
    {C : Finset ℕ} (hC : C ∈ Q.parts) : restrictPart (insertIntoPart Q C) = Q := by
  have hnotC : n + 1 ∉ C := fun h => by
    have := Finset.mem_Icc.mp (finpartition_part_subset Q hC h); omega
  ext D
  simp only [restrictPart, insertIntoPart, dif_pos hC, Finset.mem_erase, Finset.mem_image,
    Finset.mem_insert]
  constructor
  · rintro ⟨_, B, rfl | ⟨_, hBQ⟩, rfl⟩
    · rwa [Finset.erase_insert hnotC]
    · rwa [erase_top_of_mem_Q Q hBQ]
  · intro hD
    refine ⟨(finpartition_part_nonempty Q hD).ne_empty, ?_⟩
    by_cases hDC : D = C
    · subst hDC
      exact ⟨insert (n + 1) D, Or.inl rfl, Finset.erase_insert hnotC⟩
    · exact ⟨D, Or.inr ⟨hDC, hD⟩, erase_top_of_mem_Q Q hD⟩

private theorem insertInto_restrict {n : ℕ} (P : Finpartition (Finset.Icc 1 (n + 1)))
    {B : Finset ℕ} (hB : B ∈ P.parts) (htop : n + 1 ∈ B) (hns : {n + 1} ∉ P.parts) :
    B.erase (n + 1) ∈ (restrictPart P).parts ∧
      insertIntoPart (restrictPart P) (B.erase (n + 1)) = P := by
  have hne : B.erase (n + 1) ≠ ∅ := by
    intro he
    have hsub : B ⊆ {n + 1} := fun x hx => by
      by_cases hxn : x = n + 1
      · exact Finset.mem_singleton.mpr hxn
      · exfalso
        have : x ∈ (∅ : Finset ℕ) := he ▸ Finset.mem_erase.mpr ⟨hxn, hx⟩
        exact Finset.notMem_empty x this
    have hBeq : B = {n + 1} :=
      Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr htop)
    exact hns (hBeq ▸ hB)
  have hmem : B.erase (n + 1) ∈ (restrictPart P).parts := by
    simp only [restrictPart, Finset.mem_erase, Finset.mem_image]
    exact ⟨hne, B, hB, rfl⟩
  refine ⟨hmem, ?_⟩
  ext D
  simp only [insertIntoPart, dif_pos hmem, Finset.mem_insert, Finset.mem_erase]
  rw [Finset.insert_erase htop]
  constructor
  · rintro (rfl | ⟨hDB, hDr⟩)
    · exact hB
    · simp only [restrictPart, Finset.mem_erase, Finset.mem_image] at hDr
      rcases hDr with ⟨_, E, hE, rfl⟩
      have hEB : E ≠ B := fun h => hDB (h ▸ rfl)
      have hnt : n + 1 ∉ E := fun h => hEB (finpartition_part_eq P hE hB h htop)
      rwa [Finset.erase_eq_of_notMem hnt]
  · intro hD
    by_cases hDB : D = B
    · exact Or.inl hDB
    · have hnt : n + 1 ∉ D := fun h => hDB (finpartition_part_eq P hD hB h htop)
      refine Or.inr ⟨fun h => ?_, ?_⟩
      · have hsub : D = B.erase (n + 1) := h
        have hneD := finpartition_part_nonempty P hD
        rcases hneD with ⟨x, hxD⟩
        have hxB : x ∈ B := Finset.erase_subset _ _ (hsub ▸ hxD)
        exact hDB (finpartition_part_eq P hD hB hxD hxB)
      · simp only [restrictPart, Finset.mem_erase, Finset.mem_image]
        exact ⟨(finpartition_part_nonempty P hD).ne_empty, D, hD, Finset.erase_eq_of_notMem hnt⟩

private theorem card_finpartitions_stirling : ∀ n m : ℕ,
    ((Finset.univ : Finset (Finpartition (Finset.Icc 1 n))).filter
      (fun P => P.parts.card = m)).card = Nat.stirlingSecond n m
  | 0, m => by
    have hempty : Finset.Icc 1 0 = ∅ := by simp
    have huniq : ∀ P : Finpartition (Finset.Icc 1 0), P.parts = ∅ := fun P => by
      by_contra hne
      obtain ⟨B, hB⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨x, hx⟩ := finpartition_part_nonempty P hB
      have := finpartition_part_subset P hB hx
      rw [hempty] at this
      exact Finset.notMem_empty x this
    obtain ⟨P0, hP0⟩ := make_finpartition (s := Finset.Icc 1 0) ∅
      (by simp) (by simp) (by simp)
    have huniv : (Finset.univ : Finset (Finpartition (Finset.Icc 1 0))) = {P0} := by
      ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finpartition.ext ((huniq P).trans hP0.symm)
    rw [huniv]
    rcases m with _ | m <;> simp [Finset.filter_singleton, hP0, Nat.stirlingSecond]
  | n + 1, 0 => by
    rw [Nat.stirlingSecond_succ_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro P _ hcard
    obtain ⟨B, hB, _⟩ := finpartition_mem_part P (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, le_rfl⟩)
    rw [Finset.card_eq_zero.mp hcard] at hB
    exact Finset.notMem_empty B hB
  | n + 1, m + 1 => by
    set S := (Finset.univ : Finset (Finpartition (Finset.Icc 1 (n + 1)))).filter
      (fun P => P.parts.card = m + 1)
    set S1 := S.filter (fun P => {n + 1} ∈ P.parts)
    set S2 := S.filter (fun P => {n + 1} ∉ P.parts)
    have hsplit : S.card = S1.card + S2.card :=
      (Finset.card_filter_add_card_filter_not (p := fun P => {n + 1} ∈ P.parts) (s := S)).symm
    set Tm := (Finset.univ : Finset (Finpartition (Finset.Icc 1 n))).filter
      (fun Q => Q.parts.card = m)
    have h1 : S1.card = Tm.card := by
      symm
      refine Finset.card_bij (fun Q _ => insertSingletonPart Q) ?_ ?_ ?_
      · intro Q hQ
        have hQc : Q.parts.card = m := (Finset.mem_filter.mp hQ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change (insert {n + 1} Q.parts).card = m + 1
          rw [Finset.card_insert_of_notMem (singleton_notMem_parts Q), hQc]
        · exact Finset.mem_insert_self _ _
      · intro Q1 _ Q2 _ h
        have := congr_arg restrictPart h
        rwa [restrict_insertSingleton, restrict_insertSingleton] at this
      · intro P hP
        obtain ⟨hPS, hs⟩ := Finset.mem_filter.mp hP
        have hPc : P.parts.card = m + 1 := (Finset.mem_filter.mp hPS).2
        refine ⟨restrictPart P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          insertSingleton_restrict P hs⟩
        have heq := congr_arg (fun X => X.parts.card) (insertSingleton_restrict P hs)
        change (insert {n + 1} (restrictPart P).parts).card = P.parts.card at heq
        rw [Finset.card_insert_of_notMem (singleton_notMem_parts _), hPc] at heq
        omega
    set Tm1 := (Finset.univ : Finset (Finpartition (Finset.Icc 1 n))).filter
      (fun Q => Q.parts.card = m + 1)
    have h2 : S2.card = (Tm1.sigma (fun Q => Q.parts)).card := by
      symm
      refine Finset.card_bij (fun x _ => insertIntoPart x.1 x.2) ?_ ?_ ?_
      · rintro ⟨Q, C⟩ hx
        obtain ⟨hQ, hC⟩ := Finset.mem_sigma.mp hx
        have hQc : Q.parts.card = m + 1 := (Finset.mem_filter.mp hQ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [insertIntoPart, dif_pos hC]
          rw [Finset.card_insert_of_notMem (insertPart_notMem_erase Q),
            Finset.card_erase_of_mem hC, hQc]
          omega
        · simp only [insertIntoPart, dif_pos hC, Finset.mem_insert, Finset.mem_erase,
            not_or, not_and]
          refine ⟨fun h => ?_, fun _ h => singleton_notMem_parts Q h⟩
          obtain ⟨y, hy⟩ := finpartition_part_nonempty Q hC
          have : y ∈ ({n + 1} : Finset ℕ) := h ▸ Finset.mem_insert_of_mem hy
          rw [Finset.mem_singleton] at this
          have := Finset.mem_Icc.mp (finpartition_part_subset Q hC hy)
          omega
      · rintro ⟨Q1, C1⟩ hx1 ⟨Q2, C2⟩ hx2 h
        obtain ⟨_, hC1⟩ := Finset.mem_sigma.mp hx1
        obtain ⟨_, hC2⟩ := Finset.mem_sigma.mp hx2
        have hQ : Q1 = Q2 := by
          have := congr_arg restrictPart h
          rwa [restrict_insertInto Q1 hC1, restrict_insertInto Q2 hC2] at this
        subst hQ
        have hmem1 : insert (n + 1) C1 ∈ (insertIntoPart Q1 C1).parts := by
          simp [insertIntoPart, dif_pos hC1]
        have hmem2 : insert (n + 1) C2 ∈ (insertIntoPart Q1 C1).parts := by
          rw [h]; simp [insertIntoPart, dif_pos hC2]
        have hins : insert (n + 1) C1 = insert (n + 1) C2 :=
          finpartition_part_eq _ hmem1 hmem2
            (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
        have hnt1 : n + 1 ∉ C1 := fun hm => by
          have := Finset.mem_Icc.mp (finpartition_part_subset Q1 hC1 hm); omega
        have hnt2 : n + 1 ∉ C2 := fun hm => by
          have := Finset.mem_Icc.mp (finpartition_part_subset Q1 hC2 hm); omega
        have hC : C1 = C2 := by
          have := congr_arg (fun X => X.erase (n + 1)) hins
          rwa [Finset.erase_insert hnt1, Finset.erase_insert hnt2] at this
        subst hC; rfl
      · intro P hP
        obtain ⟨hPS, hns⟩ := Finset.mem_filter.mp hP
        have hPc : P.parts.card = m + 1 := (Finset.mem_filter.mp hPS).2
        obtain ⟨B, hB, htop⟩ :=
          finpartition_mem_part P (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, le_rfl⟩)
        obtain ⟨hmem, hins⟩ := insertInto_restrict P hB htop hns
        refine ⟨⟨restrictPart P, B.erase (n + 1)⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmem⟩, hins⟩
        have heq := congr_arg (fun X => X.parts.card) hins
        simp only [insertIntoPart, dif_pos hmem] at heq
        rw [Finset.card_insert_of_notMem (insertPart_notMem_erase _),
          Finset.card_erase_of_mem hmem, hPc] at heq
        have hpos : 1 ≤ (restrictPart P).parts.card := Finset.card_pos.mpr ⟨_, hmem⟩
        change (restrictPart P).parts.card - 1 + 1 = m + 1 at heq
        change (restrictPart P).parts.card = m + 1
        omega
    have hsig : (Tm1.sigma (fun Q => Q.parts)).card = (m + 1) * Tm1.card := by
      rw [Finset.card_sigma]
      have hcongr : ∑ Q ∈ Tm1, Q.parts.card = ∑ _Q ∈ Tm1, (m + 1) :=
        Finset.sum_congr rfl fun Q hQ => (Finset.mem_filter.mp hQ).2
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsplit, h1, h2, hsig, card_finpartitions_stirling n m,
      card_finpartitions_stirling n (m + 1), Nat.stirlingSecond_succ_succ, add_comm]

private theorem slb_part_unique {s : Finset ℕ} (P : Finpartition s) {B1 B2 : Finset ℕ}
    (h1 : B1 ∈ P.parts) (hc1 : B1.card = 1)
    (hm1 : ∀ C ∈ P.parts, ∀ b ∈ B1, ∃ c ∈ C, c ≤ b)
    (h2 : B2 ∈ P.parts) (hc2 : B2.card = 1)
    (hm2 : ∀ C ∈ P.parts, ∀ b ∈ B2, ∃ c ∈ C, c ≤ b) : B1 = B2 := by
  obtain ⟨b1, rfl⟩ := Finset.card_eq_one.mp hc1
  obtain ⟨b2, rfl⟩ := Finset.card_eq_one.mp hc2
  obtain ⟨c2, hc2m, hle1⟩ := hm1 {b2} h2 b1 (Finset.mem_singleton_self _)
  obtain ⟨c1, hc1m, hle2⟩ := hm2 {b1} h1 b2 (Finset.mem_singleton_self _)
  rw [Finset.mem_singleton] at hc1m hc2m
  subst hc1m; subst hc2m
  exact congr_arg singleton (le_antisymm hle2 hle1)

private def nonLastParts {s : Finset ℕ} (P : Finpartition s) : Finset (Finset ℕ) :=
  P.parts.filter fun C => ¬ (C.card = 1 ∧ ∀ D ∈ P.parts, ∀ b ∈ C, ∃ d ∈ D, d ≤ b)

private theorem card_nonLastParts {s : Finset ℕ} (P : Finpartition s)
    (hP : HasSingletonLastBlock P) : (nonLastParts P).card = P.parts.card - 1 := by
  rcases hP with ⟨B, hB, hcB, hmB⟩
  have heq : nonLastParts P = P.parts.erase B := by
    ext C
    simp only [nonLastParts, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hC, hn⟩
      exact ⟨fun hCB => hn (hCB ▸ ⟨hcB, hmB⟩), hC⟩
    · rintro ⟨hCB, hC⟩
      exact ⟨hC, fun ⟨hcC, hmC⟩ => hCB (slb_part_unique P hC hcC hmC hB hcB hmB)⟩
  rw [heq, Finset.card_erase_of_mem hB]

private theorem slb_insertSingleton {n : ℕ} (Q : Finpartition (Finset.Icc 1 (n + 1))) :
    HasSingletonLastBlock (insertSingletonPart Q) := by
  refine ⟨{n + 2}, Finset.mem_insert_self _ _, Finset.card_singleton _, ?_⟩
  intro C hC b hb
  rw [Finset.mem_singleton] at hb; subst hb
  obtain ⟨c, hc⟩ := finpartition_part_nonempty (insertSingletonPart Q) hC
  have hle := (Finset.mem_Icc.mp (finpartition_part_subset (insertSingletonPart Q) hC hc)).2
  exact ⟨c, hc, hle⟩

private theorem slb_insertInto_iff {n : ℕ} (Q : Finpartition (Finset.Icc 1 (n + 1)))
    {C : Finset ℕ} (hC : C ∈ Q.parts) :
    HasSingletonLastBlock (insertIntoPart Q C) ↔
      HasSingletonLastBlock Q ∧ C ∈ nonLastParts Q := by
  have hntC : n + 2 ∉ C := fun h => by
    have := Finset.mem_Icc.mp (finpartition_part_subset Q hC h); omega
  have hcard_ins : (insert (n + 2) C).card ≠ 1 := by
    rw [Finset.card_insert_of_notMem hntC]
    have := (finpartition_part_nonempty Q hC).card_pos
    omega
  constructor
  · rintro ⟨B, hB, hcB, hmB⟩
    have hBe : B ∈ Q.parts.erase C := by
      simp only [insertIntoPart, dif_pos hC, Finset.mem_insert] at hB
      rcases hB with rfl | hBe
      · exact absurd hcB hcard_ins
      · exact hBe
    obtain ⟨hBC, hBQ⟩ := Finset.mem_erase.mp hBe
    have hmQ : ∀ D ∈ Q.parts, ∀ b ∈ B, ∃ d ∈ D, d ≤ b := by
      intro D hD b hb
      have hbmax : b ≤ n + 1 :=
        (Finset.mem_Icc.mp (finpartition_part_subset Q hBQ hb)).2
      by_cases hDC : D = C
      · subst hDC
        have hmem : insert (n + 2) D ∈ (insertIntoPart Q D).parts := by
          simp [insertIntoPart, dif_pos hC]
        obtain ⟨d, hd, hdb⟩ := hmB _ hmem b hb
        simp only [Finset.mem_insert] at hd
        rcases hd with rfl | hdD
        · omega
        · exact ⟨d, hdD, hdb⟩
      · have hmem : D ∈ (insertIntoPart Q C).parts := by
          simp [insertIntoPart, dif_pos hC, hDC, hD]
        exact hmB D hmem b hb
    refine ⟨⟨B, hBQ, hcB, hmQ⟩, Finset.mem_filter.mpr ⟨hC, fun ⟨hcC, hmC⟩ => ?_⟩⟩
    exact hBC (slb_part_unique Q hBQ hcB hmQ hC hcC hmC)
  · rintro ⟨⟨B, hBQ, hcB, hmQ⟩, hCnl⟩
    have hBC : B ≠ C := fun h =>
      (Finset.mem_filter.mp hCnl).2 (h ▸ ⟨hcB, hmQ⟩)
    refine ⟨B, ?_, hcB, ?_⟩
    · simp [insertIntoPart, dif_pos hC, hBC, hBQ]
    · intro D hD b hb
      simp only [insertIntoPart, dif_pos hC, Finset.mem_insert, Finset.mem_erase] at hD
      rcases hD with rfl | ⟨_, hDQ⟩
      · obtain ⟨c, hcC, hcb⟩ := hmQ C hC b hb
        exact ⟨c, Finset.mem_insert_of_mem hcC, hcb⟩
      · exact hmQ D hDQ b hb

private theorem card_slb_eq_revT : ∀ n m : ℕ,
    (Finset.univ.filter (fun P : Finpartition (Finset.Icc 1 (n + 1)) =>
      P.parts.card = m + 1 ∧ HasSingletonLastBlock P)).card = revT n m
  | 0, m => by
    have h1 : Finset.Icc 1 1 = {1} := by ext x; simp
    have huniq : ∀ P : Finpartition (Finset.Icc 1 1), P.parts = {{1}} := fun P => by
      obtain ⟨B, hB, h1B⟩ := finpartition_mem_part P (x := 1) (by simp)
      have hBeq : B = {1} := Finset.Subset.antisymm
        (h1 ▸ finpartition_part_subset P hB) (Finset.singleton_subset_iff.mpr h1B)
      subst hBeq
      ext C
      simp only [Finset.mem_singleton]
      constructor
      · intro hC
        obtain ⟨x, hx⟩ := finpartition_part_nonempty P hC
        have hx1 : x = 1 := Finset.mem_singleton.mp (h1 ▸ finpartition_part_subset P hC hx)
        subst hx1
        exact finpartition_part_eq P hC hB hx h1B
      · rintro rfl; exact hB
    obtain ⟨P0, hP0⟩ := make_finpartition (s := Finset.Icc 1 1) {{1}}
      (by simp) (by intro x; rw [h1]; simp) (by simp)
    have huniv : (Finset.univ : Finset (Finpartition (Finset.Icc 1 1))) = {P0} := by
      ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finpartition.ext ((huniq P).trans hP0.symm)
    have hslb : HasSingletonLastBlock P0 := by
      refine ⟨{1}, ?_, by simp, ?_⟩
      · rw [hP0]; simp
      · intro C hC b hb
        rw [hP0, Finset.mem_singleton] at hC; subst hC
        rw [Finset.mem_singleton] at hb; subst hb
        exact ⟨1, Finset.mem_singleton_self _, le_rfl⟩
    rw [huniv]
    rcases m with _ | m <;> simp [Finset.filter_singleton, hP0, hslb, revT]
  | n + 1, 0 => by
    rw [revT, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro P _ ⟨hcard, B, hB, hcB, _⟩
    obtain ⟨C, hC⟩ := Finset.card_eq_one.mp hcard
    have hBC : B = C := Finset.mem_singleton.mp (hC ▸ hB)
    subst hBC
    have hsup := P.sup_parts
    rw [hC, Finset.sup_singleton, id_eq] at hsup
    have hci : (Finset.Icc 1 (n + 2)).card = n + 2 := by simp
    rw [← hsup, hcB] at hci
    omega
  | n + 1, m + 1 => by
    set S := Finset.univ.filter (fun P : Finpartition (Finset.Icc 1 (n + 2)) =>
      P.parts.card = m + 2 ∧ HasSingletonLastBlock P)
    set S1 := S.filter (fun P => {n + 2} ∈ P.parts)
    set S2 := S.filter (fun P => {n + 2} ∉ P.parts)
    have hsplit : S.card = S1.card + S2.card :=
      (Finset.card_filter_add_card_filter_not (p := fun P => {n + 2} ∈ P.parts) (s := S)).symm
    set St := (Finset.univ : Finset (Finpartition (Finset.Icc 1 (n + 1)))).filter
      (fun Q => Q.parts.card = m + 1)
    have h1 : S1.card = St.card := by
      symm
      refine Finset.card_bij (fun Q _ => insertSingletonPart Q) ?_ ?_ ?_
      · intro Q hQ
        have hQc : Q.parts.card = m + 1 := (Finset.mem_filter.mp hQ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
          slb_insertSingleton Q⟩, Finset.mem_insert_self _ _⟩
        change (insert {n + 2} Q.parts).card = m + 2
        rw [Finset.card_insert_of_notMem (singleton_notMem_parts Q), hQc]
      · intro Q1 _ Q2 _ h
        have := congr_arg restrictPart h
        rwa [restrict_insertSingleton, restrict_insertSingleton] at this
      · intro P hP
        obtain ⟨hPS, hs⟩ := Finset.mem_filter.mp hP
        have hPc : P.parts.card = m + 2 := (Finset.mem_filter.mp hPS).2.1
        refine ⟨restrictPart P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          insertSingleton_restrict P hs⟩
        have heq := congr_arg (fun X => X.parts.card) (insertSingleton_restrict P hs)
        change (insert {n + 2} (restrictPart P).parts).card = P.parts.card at heq
        rw [Finset.card_insert_of_notMem (singleton_notMem_parts _), hPc] at heq
        omega
    set R := Finset.univ.filter (fun Q : Finpartition (Finset.Icc 1 (n + 1)) =>
      Q.parts.card = m + 2 ∧ HasSingletonLastBlock Q)
    have h2 : S2.card = (R.sigma nonLastParts).card := by
      symm
      refine Finset.card_bij (fun x _ => insertIntoPart x.1 x.2) ?_ ?_ ?_
      · rintro ⟨Q, C⟩ hx
        obtain ⟨hQ, hCnl⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hQc, hQslb⟩ := (Finset.mem_filter.mp hQ).2
        have hC : C ∈ Q.parts := (Finset.mem_filter.mp hCnl).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
          (slb_insertInto_iff Q hC).mpr ⟨hQslb, hCnl⟩⟩, ?_⟩
        · simp only [insertIntoPart, dif_pos hC]
          rw [Finset.card_insert_of_notMem (insertPart_notMem_erase Q),
            Finset.card_erase_of_mem hC, hQc]
          omega
        · simp only [insertIntoPart, dif_pos hC, Finset.mem_insert, Finset.mem_erase,
            not_or, not_and]
          refine ⟨fun h => ?_, fun _ h => singleton_notMem_parts Q h⟩
          obtain ⟨y, hy⟩ := finpartition_part_nonempty Q hC
          have : y ∈ ({n + 2} : Finset ℕ) := h ▸ Finset.mem_insert_of_mem hy
          rw [Finset.mem_singleton] at this
          have := Finset.mem_Icc.mp (finpartition_part_subset Q hC hy)
          omega
      · rintro ⟨Q1, C1⟩ hx1 ⟨Q2, C2⟩ hx2 h
        have hC1 : C1 ∈ Q1.parts := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx1).2).1
        have hC2 : C2 ∈ Q2.parts := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx2).2).1
        have hQ : Q1 = Q2 := by
          have := congr_arg restrictPart h
          rwa [restrict_insertInto Q1 hC1, restrict_insertInto Q2 hC2] at this
        subst hQ
        have hm1 : insert (n + 2) C1 ∈ (insertIntoPart Q1 C1).parts := by
          simp [insertIntoPart, dif_pos hC1]
        have hm2 : insert (n + 2) C2 ∈ (insertIntoPart Q1 C1).parts := by
          rw [h]; simp [insertIntoPart, dif_pos hC2]
        have hins : insert (n + 2) C1 = insert (n + 2) C2 :=
          finpartition_part_eq _ hm1 hm2
            (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
        have hnt1 : n + 2 ∉ C1 := fun hm => by
          have := Finset.mem_Icc.mp (finpartition_part_subset Q1 hC1 hm); omega
        have hnt2 : n + 2 ∉ C2 := fun hm => by
          have := Finset.mem_Icc.mp (finpartition_part_subset Q1 hC2 hm); omega
        have hC : C1 = C2 := by
          have := congr_arg (fun X => X.erase (n + 2)) hins
          rwa [Finset.erase_insert hnt1, Finset.erase_insert hnt2] at this
        subst hC; rfl
      · intro P hP
        obtain ⟨hPS, hns⟩ := Finset.mem_filter.mp hP
        obtain ⟨hPc, hPslb⟩ := (Finset.mem_filter.mp hPS).2
        obtain ⟨B, hB, htop⟩ :=
          finpartition_mem_part P (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 _, le_rfl⟩)
        obtain ⟨hmem, hins⟩ := insertInto_restrict P hB htop hns
        obtain ⟨hQslb, hnl⟩ := (slb_insertInto_iff (restrictPart P) hmem).mp (hins.symm ▸ hPslb)
        refine ⟨⟨restrictPart P, B.erase (n + 2)⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, hQslb⟩⟩, hnl⟩, hins⟩
        have heq := congr_arg (fun X => X.parts.card) hins
        simp only [insertIntoPart, dif_pos hmem] at heq
        rw [Finset.card_insert_of_notMem (insertPart_notMem_erase _),
          Finset.card_erase_of_mem hmem, hPc] at heq
        have hpos : 1 ≤ (restrictPart P).parts.card := Finset.card_pos.mpr ⟨_, hmem⟩
        change (restrictPart P).parts.card - 1 + 1 = m + 2 at heq
        change (restrictPart P).parts.card = m + 2
        omega
    have hsig : (R.sigma nonLastParts).card = (m + 1) * R.card := by
      rw [Finset.card_sigma]
      have hcongr : ∑ Q ∈ R, (nonLastParts Q).card = ∑ _Q ∈ R, (m + 1) :=
        Finset.sum_congr rfl fun Q hQ => by
          obtain ⟨hQc, hQslb⟩ := (Finset.mem_filter.mp hQ).2
          rw [card_nonLastParts Q hQslb, hQc]
          omega
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsplit, h1, h2, hsig, card_finpartitions_stirling (n + 1) (m + 1),
      card_slb_eq_revT n (m + 1), revT, add_comm]

/-- Combinatorial interpretation of OEIS A163940: for `0 ≤ k ≤ n`, `T(n, k)` equals the number of
set partitions of `{1, ..., n + 1}` into `n - k + 1` blocks whose block of largest minimum element
is a singleton. -/
theorem card_singletonLastBlock_partitions {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun P : Finpartition (Finset.Icc 1 (n + 1)) =>
      P.parts.card = n - k + 1 ∧ HasSingletonLastBlock P)).card = T n k := by
  unfold T
  rw [if_pos hk, card_slb_eq_revT n (n - k)]

/-- Summing over block counts recovers Peter Bala's combinatorial interpretation (Dec. 17, 2014) of
the Gould row sums `g_n = A040027(n)` as all singleton-last-block partitions of
`{1, ..., n + 1}`. -/
theorem card_all_singletonLastBlock_partitions (n : ℕ) :
    (Finset.univ.filter
      (fun P : Finpartition (Finset.Icc 1 (n + 1)) => HasSingletonLastBlock P)).card = gould n := by
  set A := Finset.univ.filter
    (fun P : Finpartition (Finset.Icc 1 (n + 1)) => HasSingletonLastBlock P)
  have hbound : ∀ P ∈ A, P.parts.card - 1 ∈ Finset.range (n + 1) := by
    intro P _
    have hsum : ∑ B ∈ P.parts, B.card = (Finset.Icc 1 (n + 1)).card := by
      exact (Finset.card_biUnion (s := P.parts) (t := id)
        (fun B hB C hC hBC => P.disjoint hB hC hBC)).symm.trans (by
          congr 1; ext x; simp [← P.sup_parts, Finset.mem_sup])
    have hge : P.parts.card ≤ ∑ B ∈ P.parts, B.card := by
      calc
        P.parts.card = ∑ _B ∈ P.parts, 1 := by simp
        _ ≤ ∑ B ∈ P.parts, B.card :=
          Finset.sum_le_sum fun B hB => (finpartition_part_nonempty P hB).card_pos
    have hci : (Finset.Icc 1 (n + 1)).card = n + 1 := by simp
    rw [Finset.mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hbound]
  have hfib : ∀ m ∈ Finset.range (n + 1),
      (A.filter (fun P => P.parts.card - 1 = m)).card = revT n m := by
    intro m _
    rw [← card_slb_eq_revT n m]
    congr 1
    ext P
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hslb, hcm⟩
      rcases hslb with ⟨B, hB, hcB, hmB⟩
      have hpos : 1 ≤ P.parts.card := Finset.card_pos.mpr ⟨B, hB⟩
      exact ⟨by omega, ⟨B, hB, hcB, hmB⟩⟩
    · rintro ⟨hcm, hslb⟩
      exact ⟨hslb, by omega⟩
  rw [Finset.sum_congr rfl hfib]
  unfold gould T
  rw [← Finset.sum_range_reflect (fun m => revT n m) (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := by rw [Finset.mem_range] at hk; omega
  simp [hle]

/-! ## Section 2: Bala's Conjectures (i) and (ii), differential laws, and inverse recurrence -/

private theorem revT_bala_explicit : ∀ n m : ℕ, m ≤ n →
    (revT n m : ℤ) = (Nat.stirlingSecond n m : ℤ) +
      (m : ℤ) * ∑ j ∈ Finset.range (n - m),
        (-1 : ℤ) ^ j * (Nat.stirlingSecond n (m + 1 + j) : ℤ) * (Nat.factorial j : ℤ)
  | 0, 0, _ => by simp [revT, Nat.stirlingSecond]
  | n + 1, 0, _ => by simp [revT]
  | n + 1, m + 1, hmn => by
    rcases eq_or_lt_of_le hmn with heq | hlt
    · rw [heq]; simp [revT_self, Nat.stirlingSecond_self]
    · have ih := revT_bala_explicit n (m + 1) (by omega)
      set L := n - (m + 1)
      have hlen : n + 1 - (m + 1) = L + 1 := by omega
      have htel :
          ∑ j ∈ Finset.range (L + 1),
              (-1 : ℤ) ^ j * (Nat.stirlingSecond (n + 1) (m + 2 + j) : ℤ) *
                (Nat.factorial j : ℤ) -
            ((m + 1 : ℕ) : ℤ) * ∑ j ∈ Finset.range L,
              (-1 : ℤ) ^ j * (Nat.stirlingSecond n (m + 2 + j) : ℤ) *
                (Nat.factorial j : ℤ) =
          (Nat.stirlingSecond n (m + 1) : ℤ) := by
        have hext :
            ∑ j ∈ Finset.range L,
                (-1 : ℤ) ^ j * (Nat.stirlingSecond n (m + 2 + j) : ℤ) * (Nat.factorial j : ℤ) =
              ∑ j ∈ Finset.range (L + 1),
                (-1 : ℤ) ^ j * (Nat.stirlingSecond n (m + 2 + j) : ℤ) * (Nat.factorial j : ℤ) := by
          rw [Finset.sum_range_succ,
            Nat.stirlingSecond_eq_zero_of_lt (show n < m + 2 + L by omega)]
          simp
        rw [hext, Finset.mul_sum, ← Finset.sum_sub_distrib]
        set F : ℕ → ℤ := fun j =>
          (-1 : ℤ) ^ j * (Nat.factorial j : ℤ) * (Nat.stirlingSecond n (m + 1 + j) : ℤ)
        have hterm : ∀ j ∈ Finset.range (L + 1),
            (-1 : ℤ) ^ j * (Nat.stirlingSecond (n + 1) (m + 2 + j) : ℤ) *
                (Nat.factorial j : ℤ) -
              ((m + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ j * (Nat.stirlingSecond n (m + 2 + j) : ℤ) *
                (Nat.factorial j : ℤ)) =
            F j - F (j + 1) := by
          intro j _
          have hs : Nat.stirlingSecond (n + 1) (m + 2 + j) =
              (m + 2 + j) * Nat.stirlingSecond n (m + 2 + j) +
                Nat.stirlingSecond n (m + 1 + j) := by
            rw [show m + 2 + j = (m + 1 + j) + 1 by omega]
            exact Nat.stirlingSecond_succ_succ n (m + 1 + j)
          simp only [F, hs, pow_succ, Nat.factorial_succ,
            show m + 1 + (j + 1) = m + 2 + j by omega]
          push_cast
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub']
        have hF0 : F 0 = (Nat.stirlingSecond n (m + 1) : ℤ) := by simp [F]
        have hFL : F (L + 1) = 0 := by
          simp only [F, show m + 1 + (L + 1) = n + 1 by omega,
            Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, mul_zero]
        rw [hF0, hFL, sub_zero]
      rw [revT, Nat.cast_add, Nat.cast_mul, ih, hlen]
      simp only [show m + 1 + 1 = m + 2 by omega] at htel ⊢
      push_cast at htel ⊢
      linear_combination (-(m + 1 : ℤ)) * htel

/-- **Peter Bala's Conjecture (i)** (OEIS A163940, Jul. 23, 2013): explicit formula for `T(n, k)`
in terms of Stirling numbers of the second kind and alternating factorials, for all `0 ≤ k ≤ n`. -/
theorem bala_explicit_stirling {n k : ℕ} (hk : k ≤ n) :
    (T n k : ℤ) = (Nat.stirlingSecond n (n - k) : ℤ) +
      ((n - k : ℕ) : ℤ) * ∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ j * (Nat.stirlingSecond n (n + 1 + j - k) : ℤ) * (Nat.factorial j : ℤ) := by
  unfold T
  rw [if_pos hk, revT_bala_explicit n (n - k) (Nat.sub_le n k), show n - (n - k) = k by omega]
  refine congr_arg _ (congr_arg _ (Finset.sum_congr rfl fun j _ => ?_))
  rw [show n - k + 1 + j = n + 1 + j - k by omega]

/-- Compact shifted-Stirling representation of `T(n, k)` for all `0 ≤ k ≤ n`:
`T(n, k) = ∑_{j = 0}^k (-1)^j j! S(n + 1, n + 1 + j - k)`. -/
theorem T_eq_shifted_stirling_sum {n k : ℕ} (hk : k ≤ n) :
    (T n k : ℤ) = ∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ j * (Nat.factorial j : ℤ) * (Nat.stirlingSecond (n + 1) (n + 1 + j - k) : ℤ) := by
  rw [bala_explicit_stirling hk]
  set m := n - k
  have hsub : ∀ j : ℕ, n + 1 + j - k = m + 1 + j := fun j => by omega
  simp_rw [hsub]
  set G : ℕ → ℤ := fun j =>
    (-1 : ℤ) ^ j * (Nat.factorial j : ℤ) * (Nat.stirlingSecond n (m + j) : ℤ)
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ j * (Nat.factorial j : ℤ) * (Nat.stirlingSecond (n + 1) (m + 1 + j) : ℤ) =
        (m : ℤ) * ((-1 : ℤ) ^ j * (Nat.stirlingSecond n (m + 1 + j) : ℤ) * (Nat.factorial j : ℤ)) +
          (G j - G (j + 1)) := by
    intro j _
    have hs : Nat.stirlingSecond (n + 1) (m + 1 + j) =
        (m + 1 + j) * Nat.stirlingSecond n (m + 1 + j) + Nat.stirlingSecond n (m + j) := by
      rw [show m + 1 + j = (m + j) + 1 by omega]
      exact Nat.stirlingSecond_succ_succ n (m + j)
    simp only [G, hs, pow_succ, Nat.factorial_succ, show m + (j + 1) = m + 1 + j by omega]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub']
  rw [Finset.sum_range_succ,
    Nat.stirlingSecond_eq_zero_of_lt (show n < m + 1 + k by omega)]
  simp only [G, pow_zero, Nat.factorial_zero, one_mul, add_zero, Nat.cast_zero, mul_zero, zero_mul,
    add_zero, show m + (k + 1) = n + 1 by omega,
    Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n), sub_zero]
  ring

/-- The `n`-th row polynomial `R_n(x) = ∑_{k = 0}^n T(n, k) x^k` of OEIS A163940. -/
noncomputable def rowPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (T n k : ℤ) * Polynomial.X ^ k

/-- The `n`-th reversed row polynomial `Q_n(y) = ∑_{m = 0}^n revT(n, m) y^m`. -/
noncomputable def revRowPoly (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n + 1), Polynomial.C (revT n m : ℤ) * Polynomial.X ^ m

/-- The `n`-th Touchard (exponential / Bell) polynomial `B_n(y) = ∑_{m = 0}^n S(n, m) y^m`. -/
noncomputable def touchardPoly (n : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (n + 1), Polynomial.C (Nat.stirlingSecond n m : ℤ) * Polynomial.X ^ m

/-- The reciprocal Touchard-Stirling polynomial `B*_n(x) = ∑_{k = 0}^{n - 1} S(n, n - k) x^k`
(`n ≥ 1`, `0` for `n = 0`); `recipStirlingPoly (n + 1)` is Meijer's Stirling companion `ST_n(x)`. -/
noncomputable def recipStirlingPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range n, Polynomial.C (Nat.stirlingSecond n (n - k) : ℤ) * Polynomial.X ^ k

private theorem coeff_rowPoly (n k : ℕ) : Polynomial.coeff (rowPoly n) k = (T n k : ℤ) := by
  unfold rowPoly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_boole, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [isMeijerTriangle_T.1 n k (by omega), Nat.cast_zero]

private theorem coeff_revRowPoly (n m : ℕ) :
    Polynomial.coeff (revRowPoly n) m = (revT n m : ℤ) := by
  unfold revRowPoly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_boole, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [revT_eq_zero_of_lt (by omega), Nat.cast_zero]

private theorem coeff_touchardPoly (n m : ℕ) :
    Polynomial.coeff (touchardPoly n) m = (Nat.stirlingSecond n m : ℤ) := by
  unfold touchardPoly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_boole, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero]

private theorem coeff_recipStirlingPoly (n k : ℕ) :
    Polynomial.coeff (recipStirlingPoly n) k =
      if k < n then (Nat.stirlingSecond n (n - k) : ℤ) else 0 := by
  unfold recipStirlingPoly
  simp [Polynomial.coeff_X_pow]

private theorem coeff_X_mul_deriv (p : Polynomial ℤ) (m : ℕ) :
    Polynomial.coeff (Polynomial.X * Polynomial.derivative p) m =
      (m : ℤ) * Polynomial.coeff p m := by
  rcases m with _ | m
  · simp
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

/-- Inhomogeneous differential recurrence `Q_{n + 1}(y) = y Q'_n(y) + B_{n + 1}(y)` (`n ≥ 0`)
coupling the reversed OEIS A163940 polynomials to the Touchard polynomials. -/
theorem revRowPoly_diff_recurrence (n : ℕ) :
    revRowPoly (n + 1) =
      Polynomial.X * Polynomial.derivative (revRowPoly n) + touchardPoly (n + 1) := by
  ext m
  rw [Polynomial.coeff_add, coeff_revRowPoly, coeff_X_mul_deriv, coeff_revRowPoly,
    coeff_touchardPoly]
  rcases m with _ | m
  · simp [revT]
  · change (revT (n + 1) (m + 1) : ℤ) =
        ((m + 1 : ℕ) : ℤ) * (revT n (m + 1) : ℤ) + (Nat.stirlingSecond (n + 1) (m + 1) : ℤ)
    rw [revT]; push_cast; ring

private theorem touchardPoly_diff_recurrence (n : ℕ) :
    touchardPoly (n + 1) =
      Polynomial.X * (Polynomial.derivative (touchardPoly n) + touchardPoly n) := by
  ext m
  rw [mul_add, Polynomial.coeff_add, coeff_X_mul_deriv, coeff_touchardPoly, coeff_touchardPoly]
  rcases m with _ | m
  · simp
  · rw [Polynomial.coeff_X_mul, coeff_touchardPoly, Nat.stirlingSecond_succ_succ]
    push_cast
    ring

/-- Differential recurrence `R_{n + 1}(x) = n x R_n(x) - x^2 R'_n(x) + ST_n(x)` (`n ≥ 0`)
governing the OEIS A163940 row polynomials and Meijer's companion
`ST_n = recipStirlingPoly (n + 1)`. -/
theorem rowPoly_meijer_diff_recurrence (n : ℕ) :
    rowPoly (n + 1) =
      Polynomial.C (n : ℤ) * Polynomial.X * rowPoly n -
        Polynomial.X ^ 2 * Polynomial.derivative (rowPoly n) +
        recipStirlingPoly (n + 1) := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
    coeff_rowPoly, coeff_recipStirlingPoly]
  rcases k with _ | k
  · simp [T, revT_self, Nat.stirlingSecond_self]
  · rw [Polynomial.coeff_X_mul, coeff_rowPoly]
    have hx2 : Polynomial.coeff (Polynomial.X ^ 2 * Polynomial.derivative (rowPoly n)) (k + 1) =
        (k : ℤ) * (T n k : ℤ) := by
      rcases k with _ | k
      · rw [pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]; simp
      · rw [pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
          Polynomial.coeff_derivative, coeff_rowPoly]
        push_cast
        ring
    rw [hx2]
    by_cases hkn : k < n
    · rw [if_pos (by omega)]
      simp only [T, show k + 1 ≤ n + 1 by omega, show k ≤ n by omega, ↓reduceIte,
        Nat.add_sub_add_right]
      obtain ⟨q, hq⟩ : ∃ q : ℕ, n - k = q + 1 := ⟨n - k - 1, by omega⟩
      rw [hq]
      have hrv : revT (n + 1) (q + 1) = (q + 1) * revT n (q + 1) +
          Nat.stirlingSecond (n + 1) (q + 1) := rfl
      rw [hrv]
      have hq' : (q + 1 : ℤ) = (n : ℤ) - (k : ℤ) := by omega
      push_cast
      linear_combination (revT n (q + 1) : ℤ) * hq'
    · rcases eq_or_lt_of_le (show n ≤ k by omega) with rfl | hgt
      · simp [T, revT]
      · rw [if_neg (by omega), isMeijerTriangle_T.1 (n + 1) (k + 1) (by omega),
          isMeijerTriangle_T.1 n k hgt]
        simp

private theorem touchardPoly_binomial_recurrence : ∀ n : ℕ,
    touchardPoly (n + 1) =
      Polynomial.X * ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (Nat.choose n j : ℤ) * touchardPoly j
  | 0 => by simp [touchardPoly, Finset.sum_range_succ, Nat.stirlingSecond]
  | n + 1 => by
    rw [touchardPoly_diff_recurrence (n + 1), touchardPoly_binomial_recurrence n]
    have hder : Polynomial.derivative
        (Polynomial.X * ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (Nat.choose n j : ℤ) * touchardPoly j) =
        (∑ j ∈ Finset.range (n + 1), Polynomial.C (Nat.choose n j : ℤ) * touchardPoly j) +
          ∑ j ∈ Finset.range (n + 1), Polynomial.C (Nat.choose n j : ℤ) *
            (Polynomial.X * Polynomial.derivative (touchardPoly j)) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, map_sum, Finset.mul_sum]
      refine congr_arg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [Polynomial.derivative_C_mul]
      ring
    rw [hder]
    have hcomb :
        (∑ j ∈ Finset.range (n + 1), Polynomial.C (Nat.choose n j : ℤ) * touchardPoly j) +
          (∑ j ∈ Finset.range (n + 1), Polynomial.C (Nat.choose n j : ℤ) *
            (Polynomial.X * Polynomial.derivative (touchardPoly j))) +
          Polynomial.X * (∑ j ∈ Finset.range (n + 1),
            Polynomial.C (Nat.choose n j : ℤ) * touchardPoly j) =
        (∑ j ∈ Finset.range (n + 1), Polynomial.C (Nat.choose n j : ℤ) * touchardPoly j) +
          ∑ j ∈ Finset.range (n + 1),
            Polynomial.C (Nat.choose n j : ℤ) * touchardPoly (j + 1) := by
      rw [Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      refine congr_arg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [touchardPoly_diff_recurrence j]
      ring
    rw [hcomb]
    congr 1
    conv_rhs => rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    conv_lhs => rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, map_one, one_mul]
    have hmid :
        (∑ j ∈ Finset.range n, Polynomial.C (Nat.choose n (j + 1) : ℤ) * touchardPoly (j + 1)) +
          (∑ j ∈ Finset.range n, Polynomial.C (Nat.choose n j : ℤ) * touchardPoly (j + 1)) =
        ∑ j ∈ Finset.range n,
          Polynomial.C (Nat.choose (n + 1) (j + 1) : ℤ) * touchardPoly (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, map_add]
      ring
    rw [← hmid]
    abel

/-- Shifted sequence `shiftedRev 0 = 0`, `shiftedRev (n + 1) = revRowPoly n`, obeying the identical
homogeneous binomial-Pascal recurrence as `touchardPoly` for all `n ≥ 1`. -/
private noncomputable def shiftedRev : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 => revRowPoly n

private theorem shiftedRev_diff_recurrence (j : ℕ) :
    shiftedRev (j + 1) = Polynomial.X * Polynomial.derivative (shiftedRev j) + touchardPoly j := by
  rcases j with _ | j
  · simp [shiftedRev, revRowPoly, revT, touchardPoly]
  · exact revRowPoly_diff_recurrence j

private theorem shiftedRev_binomial_recurrence : ∀ n : ℕ, 1 ≤ n →
    shiftedRev (n + 1) =
      Polynomial.X * ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (Nat.choose n j : ℤ) * shiftedRev j
  | 0, h => absurd h (by omega)
  | 1, _ => by
    simp [shiftedRev, Finset.sum_range_succ, revRowPoly, revT, Nat.stirlingSecond]
  | n + 2, _ => by
    have ih := shiftedRev_binomial_recurrence (n + 1) (by omega)
    rw [shiftedRev_diff_recurrence (n + 2), ih, touchardPoly_binomial_recurrence (n + 1)]
    have hder : Polynomial.derivative
        (Polynomial.X * ∑ j ∈ Finset.range (n + 2),
          Polynomial.C (Nat.choose (n + 1) j : ℤ) * shiftedRev j) =
        (∑ j ∈ Finset.range (n + 2), Polynomial.C (Nat.choose (n + 1) j : ℤ) * shiftedRev j) +
          ∑ j ∈ Finset.range (n + 2), Polynomial.C (Nat.choose (n + 1) j : ℤ) *
            (Polynomial.X * Polynomial.derivative (shiftedRev j)) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, map_sum, Finset.mul_sum]
      refine congr_arg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [Polynomial.derivative_C_mul]
      ring
    rw [hder, mul_add, add_assoc, ← mul_add, ← Finset.sum_add_distrib, ← mul_add]
    congr 1
    have hrhs : ∀ j ∈ Finset.range (n + 2),
        Polynomial.C (Nat.choose (n + 1) j : ℤ) *
            (Polynomial.X * Polynomial.derivative (shiftedRev j)) +
          Polynomial.C (Nat.choose (n + 1) j : ℤ) * touchardPoly j =
        Polynomial.C (Nat.choose (n + 1) j : ℤ) * shiftedRev (j + 1) := fun j _ => by
      rw [shiftedRev_diff_recurrence j]; ring
    rw [Finset.sum_congr rfl hrhs]
    conv_rhs => rw [Finset.sum_range_succ' _ (n + 2), Finset.sum_range_succ _ (n + 1)]
    conv_lhs => rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ (n + 1)]
    have hs0 : shiftedRev 0 = 0 := rfl
    have hsk : ∀ k : ℕ, shiftedRev (k + 1) = revRowPoly k := fun _ => rfl
    simp only [hs0, hsk, mul_zero, add_zero, Nat.choose_self, Nat.cast_one, map_one, one_mul]
    have hmid :
        (∑ j ∈ Finset.range (n + 1),
            Polynomial.C (Nat.choose (n + 1) (j + 1) : ℤ) * revRowPoly j) +
          (∑ j ∈ Finset.range (n + 1),
            Polynomial.C (Nat.choose (n + 1) j : ℤ) * revRowPoly j) =
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (Nat.choose (n + 2) (j + 1) : ℤ) * revRowPoly j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ (n + 1) j, Nat.cast_add, map_add]
      ring
    rw [← hmid]
    abel

/-- **Peter Bala's Conjecture (ii)** (OEIS A163940, Jul. 23, 2013): binomial row-polynomial
recurrence `R_n(x) = n x^(n - 1) + ∑_{k = 1}^{n - 1} C(n, k + 1) x^(n - k - 1) R_k(x)` for all
`n ≥ 1`. -/
theorem bala_rowPoly_recurrence {n : ℕ} (hn : 1 ≤ n) :
    rowPoly n =
      Polynomial.C (n : ℤ) * Polynomial.X ^ (n - 1) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          Polynomial.C (Nat.choose n (k + 1) : ℤ) * Polynomial.X ^ (n - k - 1) * rowPoly k := by
  have hrev := shiftedRev_binomial_recurrence n hn
  change revRowPoly n = _ at hrev
  ext j
  rw [Polynomial.coeff_add, coeff_rowPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_boole, Polynomial.finsetSum_coeff]
  by_cases hjn : j < n
  · have hc := congr_arg (Polynomial.coeff · (n - j)) hrev
    obtain ⟨q, hq⟩ : ∃ q : ℕ, n - j = q + 1 := ⟨n - j - 1, by omega⟩
    rw [coeff_revRowPoly, hq, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff] at hc
    have hT : (T n j : ℤ) = (revT n (q + 1) : ℤ) := by
      unfold T; rw [if_pos (by omega), hq]
    rw [hT, hc]
    have hsplit_n :
        ∑ b ∈ Finset.range (n + 1),
            (Polynomial.C (Nat.choose n b : ℤ) * shiftedRev b).coeff q =
          (∑ i ∈ Finset.range (n - 1),
              (Polynomial.C (Nat.choose n (i + 2) : ℤ) * revRowPoly (i + 1)).coeff q) +
            (if q = 0 then (n : ℤ) else 0) := by
      obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ' _ (n' + 1), Finset.sum_range_succ' _ n']
      have hs0 : shiftedRev 0 = 0 := rfl
      have hs1 : shiftedRev 1 = 1 := by simp [shiftedRev, revRowPoly, revT]
      have hsk : ∀ i : ℕ, shiftedRev (i + 1 + 1) = revRowPoly (i + 1) := fun _ => rfl
      have hc1 : Nat.choose (n' + 1) 1 = n' + 1 := Nat.choose_one_right (n' + 1)
      simp only [zero_add, hs0, hs1, hsk, hc1, mul_zero, Polynomial.coeff_zero, add_zero,
        mul_one, Polynomial.coeff_C, Nat.add_sub_cancel]
    rw [hsplit_n]
    have hq0 : (q = 0) ↔ (j = n - 1) := by omega
    have hfirst : (if q = 0 then (n : ℤ) else 0) = if j = n - 1 then (n : ℤ) else 0 := by
      by_cases h : q = 0
      · rw [if_pos h, if_pos (hq0.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hq0.mpr h'))]
    rw [add_comm _ (if q = 0 then (n : ℤ) else 0), hfirst]
    refine congr_arg _ ?_
    have hbij :
        ∑ i ∈ Finset.range (n - 1),
            Polynomial.coeff
              (Polynomial.C (Nat.choose n (i + 2) : ℤ) * revRowPoly (i + 1)) q =
          ∑ k ∈ Finset.Icc 1 (n - 1),
            Polynomial.coeff
              (Polynomial.C (Nat.choose n (k + 1) : ℤ) *
                Polynomial.X ^ (n - k - 1) * rowPoly k) j := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i1 _ i2 _ h; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_C_mul, coeff_revRowPoly, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow_mul']
        refine congr_arg _ ?_
        by_cases hle : n - (i + 1) - 1 ≤ j
        · rw [if_pos hle, coeff_rowPoly]
          unfold T
          have hsub : j - (n - (i + 1) - 1) ≤ i + 1 := by omega
          rw [if_pos hsub, show i + 1 - (j - (n - (i + 1) - 1)) = q by omega]
        · rw [if_neg hle, revT_eq_zero_of_lt (by omega), Nat.cast_zero]
    exact hbij
  · rw [if_neg (by omega), zero_add]
    have hTj : (T n j : ℤ) = 0 := by
      rcases eq_or_lt_of_le (show n ≤ j by omega) with rfl | hgt
      · rw [T_boundary_and_pos.2.1 n hn, Nat.cast_zero]
      · rw [isMeijerTriangle_T.1 n j hgt, Nat.cast_zero]
    rw [hTj]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_rowPoly]
      have htk : T k (j - (n - k - 1)) = 0 := by
        rcases eq_or_lt_of_le (show k ≤ j - (n - k - 1) by omega) with heq | hgt
        · rw [← heq, T_boundary_and_pos.2.1 k hk.1]
        · exact isMeijerTriangle_T.1 k _ hgt
      rw [htk, Nat.cast_zero, mul_zero]
    · exact mul_zero _

/-- Evaluating Bala's row recurrence at `x = 1` yields the homogeneous binomial recurrence for
the Gould numbers `g_n = ∑_{k = 0}^{n - 1} C(n, k + 1) g_k` (`n ≥ 1`, `g_0 = 1`). -/
theorem gould_binomial_recurrence {n : ℕ} (hn : 1 ≤ n) :
    gould n = ∑ k ∈ Finset.range n, Nat.choose n (k + 1) * gould k := by
  have hev : ∀ m : ℕ, Polynomial.eval 1 (rowPoly m) = (gould m : ℤ) := fun m => by
    simp [rowPoly, gould, Polynomial.eval_finsetSum]
  have h := congr_arg (Polynomial.eval 1) (bala_rowPoly_recurrence hn)
  rw [hev, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow,
    one_pow, mul_one, Polynomial.eval_finsetSum] at h
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n - 1),
          Polynomial.eval 1
            (Polynomial.C (Nat.choose n (k + 1) : ℤ) * Polynomial.X ^ (n - k - 1) * rowPoly k) =
        ∑ k ∈ Finset.range (n - 1), (Nat.choose n (k + 2) : ℤ) * (gould (k + 1) : ℤ) := by
    symm
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k1 _ k2 _ hk; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; simp [hev]
  rw [hsum] at h
  have hrhs : ((∑ k ∈ Finset.range n, Nat.choose n (k + 1) * gould k : ℕ) : ℤ) =
      (n : ℤ) + ∑ k ∈ Finset.range (n - 1),
        (Nat.choose n (k + 2) : ℤ) * (gould (k + 1) : ℤ) := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ' _ m]
    have hg0 : gould 0 = 1 := rfl
    have hc1 : Nat.choose (m + 1) 1 = m + 1 := Nat.choose_one_right (m + 1)
    simp only [zero_add, hc1, hg0, mul_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_sum,
      Nat.cast_mul]
    rw [add_comm]
  exact Int.ofNat.inj (h.trans hrhs.symm)

/-- Inverse binomial recurrence connecting `R_n(x)` to the polynomials `V_n(x) = -R_n(-x)`
introduced by Dragovich and Misic (2014, eq. (3.9)):
`∑_{j = 1}^{n + 1} (-1)^j C(n + 1, j) x^(n + 1 - j) R_j(x) = (-1)^(n + 1) R_n(x)` for `n ≥ 1`. -/
theorem dragovich_misic_inverse_recurrence {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (n + 1),
        Polynomial.C ((-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ)) *
          Polynomial.X ^ (n + 1 - j) * rowPoly j =
      Polynomial.C ((-1 : ℤ) ^ (n + 1)) * rowPoly n := by
  have halt : ∀ m : ℕ, 1 ≤ m →
      ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) = 0 := fun m hm => by
    have h := (add_pow (-1 : ℤ) 1 m).symm
    simp only [neg_add_cancel, zero_pow (show m ≠ 0 by omega), one_pow, mul_one] at h
    exact h
  have hexp : ∀ j ∈ Finset.Icc 1 (n + 1),
      Polynomial.C ((-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ)) *
          Polynomial.X ^ (n + 1 - j) * rowPoly j =
        Polynomial.C ((-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ) * (j : ℤ)) *
            Polynomial.X ^ n +
          ∑ k ∈ Finset.Icc 1 n,
            Polynomial.C (if k + 1 ≤ j then
              (-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ) * (Nat.choose j (k + 1) : ℤ) else 0) *
              Polynomial.X ^ (n - k) * rowPoly k := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [bala_rowPoly_recurrence hj.1, mul_add]
    congr 1
    · have hexp : (n + 1 - j) + (j - 1) = n := by omega
      calc Polynomial.C ((-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ)) *
              Polynomial.X ^ (n + 1 - j) * (Polynomial.C (j : ℤ) * Polynomial.X ^ (j - 1))
          = Polynomial.C ((-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ)) * Polynomial.C (j : ℤ) *
              (Polynomial.X ^ (n + 1 - j) * Polynomial.X ^ (j - 1)) := by ring
        _ = Polynomial.C ((-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ) * (j : ℤ)) *
              Polynomial.X ^ n := by rw [← map_mul, ← pow_add, hexp]
    · rw [Finset.mul_sum]
      have hsub : Finset.Icc 1 (j - 1) ⊆ Finset.Icc 1 n := fun k hk => by
        rw [Finset.mem_Icc] at hk ⊢; omega
      have hterm : ∀ k ∈ Finset.Icc 1 (j - 1),
          Polynomial.C ((-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ)) * Polynomial.X ^ (n + 1 - j) *
              (Polynomial.C (Nat.choose j (k + 1) : ℤ) * Polynomial.X ^ (j - k - 1) * rowPoly k) =
            Polynomial.C (if k + 1 ≤ j then
              (-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ) * (Nat.choose j (k + 1) : ℤ) else 0) *
              Polynomial.X ^ (n - k) * rowPoly k := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [if_pos (by omega), show n - k = (n + 1 - j) + (j - k - 1) by omega, pow_add]
        simp only [map_mul]
        ring
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_subset hsub fun k hk hnot => ?_
      rw [Finset.mem_Icc] at hk hnot
      rw [if_neg (by omega), map_zero, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
  have hlead :
      ∑ j ∈ Finset.Icc 1 (n + 1),
          Polynomial.C ((-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ) * (j : ℤ)) *
            Polynomial.X ^ n = 0 := by
    rw [← Finset.sum_mul]
    suffices hs : ∑ j ∈ Finset.Icc 1 (n + 1),
        (-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ) * (j : ℤ) = 0 by
      rw [← map_sum, hs, map_zero, zero_mul]
    have hbij :
        ∑ j ∈ Finset.Icc 1 (n + 1), (-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ) * (j : ℤ) =
          -((n + 1 : ℕ) : ℤ) * ∑ i ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ i * (Nat.choose n i : ℤ) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i1 _ i2 _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        have hcn : Nat.choose (n + 1) (i + 1) * (i + 1) = (n + 1) * Nat.choose n i := by
          exact (Nat.add_one_mul_choose_eq n i).symm
        have hc : (Nat.choose (n + 1) (i + 1) : ℤ) * ((i + 1 : ℕ) : ℤ) =
            ((n + 1 : ℕ) : ℤ) * (Nat.choose n i : ℤ) := by exact_mod_cast hcn
        rw [pow_succ, mul_assoc ((-1 : ℤ) ^ i * (-1)), hc]
        ring
    rw [hbij, halt n hn, mul_zero]
  rw [hlead, zero_add, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.Icc 1 n,
      ∑ j ∈ Finset.Icc 1 (n + 1),
          Polynomial.C (if k + 1 ≤ j then
            (-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ) * (Nat.choose j (k + 1) : ℤ) else 0) *
            Polynomial.X ^ (n - k) * rowPoly k =
        if k = n then Polynomial.C ((-1 : ℤ) ^ (n + 1)) * rowPoly n else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hcol :
        ∑ j ∈ Finset.Icc 1 (n + 1),
            Polynomial.C (if k + 1 ≤ j then
              (-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ) * (Nat.choose j (k + 1) : ℤ) else 0) *
              Polynomial.X ^ (n - k) * rowPoly k =
          Polynomial.C (∑ j ∈ Finset.Icc (k + 1) (n + 1),
            (-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ) * (Nat.choose j (k + 1) : ℤ)) *
            Polynomial.X ^ (n - k) * rowPoly k := by
      simp_rw [mul_assoc, ← Finset.sum_mul, ← map_sum]
      refine congr_arg (· * (Polynomial.X ^ (n - k) * rowPoly k)) (congr_arg Polynomial.C ?_)
      refine ((Finset.sum_subset
        (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; exact ⟨by omega, hj.2⟩)
        fun j hj hnot => by
          rw [Finset.mem_Icc] at hj hnot; exact if_neg (by omega)).symm).trans
        (Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_Icc.mp hj).1)
    rw [hcol]
    have hcsum :
        ∑ j ∈ Finset.Icc (k + 1) (n + 1),
            (-1 : ℤ) ^ j * (Nat.choose (n + 1) j : ℤ) * (Nat.choose j (k + 1) : ℤ) =
          (-1 : ℤ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℤ) *
            ∑ i ∈ Finset.range (n - k + 1), (-1 : ℤ) ^ i * (Nat.choose (n - k) i : ℤ) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun i _ => k + 1 + i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i1 _ i2 _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - (k + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        have hcm : Nat.choose (n + 1) (k + 1 + i) * Nat.choose (k + 1 + i) (k + 1) =
            Nat.choose (n + 1) (k + 1) * Nat.choose (n - k) i := by
          have h1 := Nat.choose_mul (n := n + 1) (k := k + 1 + i) (s := k + 1) (by omega)
          rw [show n + 1 - (k + 1) = n - k by omega,
            show k + 1 + i - (k + 1) = i by omega] at h1
          exact h1
        have hcm' : (Nat.choose (n + 1) (k + 1 + i) : ℤ) * (Nat.choose (k + 1 + i) (k + 1) : ℤ) =
            (Nat.choose (n + 1) (k + 1) : ℤ) * (Nat.choose (n - k) i : ℤ) := by
          exact_mod_cast hcm
        calc (-1 : ℤ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℤ) *
                ((-1 : ℤ) ^ i * (Nat.choose (n - k) i : ℤ))
            = (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ i *
                ((Nat.choose (n + 1) (k + 1) : ℤ) * (Nat.choose (n - k) i : ℤ)) := by ring
          _ = (-1 : ℤ) ^ (k + 1 + i) * (Nat.choose (n + 1) (k + 1 + i) : ℤ) *
                (Nat.choose (k + 1 + i) (k + 1) : ℤ) := by rw [← hcm', pow_add]; ring
    rw [hcsum]
    by_cases hkn : k = n
    · subst hkn; simp
    · rw [if_neg hkn, halt (n - k) (by omega), mul_zero, map_zero, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hinner]
  simp [hn]

/-! ## Section 3: Pascal pencil, real-rootedness, Touchard-Bell sandwich, and ultra-log-concavity -/

/-- Specification that `r 0 < r 1 < ... < r (m - 1) < 0` lists all real roots of an integer
polynomial `p` of real degree `m` (forcing `m` simple strictly negative real roots and no
nonreal complex roots). -/
def IsOrderedNegRoots (p : Polynomial ℤ) (m : ℕ) (r : ℕ → ℝ) : Prop :=
  (Polynomial.map (Int.castRingHom ℝ) p).natDegree = m ∧
    (∀ i : ℕ, i + 1 < m → r i < r (i + 1)) ∧
    (∀ i : ℕ, i < m → r i < 0) ∧
    ∀ x : ℝ, Polynomial.aeval x p = 0 ↔ ∃ i : ℕ, i < m ∧ x = r i

/-- One-parameter Pascal pencil
`pascalPencil s N r = ∑_{j = 0}^r C(r, j) (A_{N - r + j}(y) + s B_{N - r + j}(y))` over `ℝ`,
interpolating between the shifted OEIS A163940 array (`s = 0`) and the Touchard array (`s → ∞`). -/
noncomputable def pascalPencil (s : ℝ) (N r : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (r + 1),
    Polynomial.C (Nat.choose r j : ℝ) *
      ((if N - r + j = 0 then 0
        else Polynomial.map (Int.castRingHom ℝ) (revRowPoly (N - r + j - 1))) +
        Polynomial.C s * Polynomial.map (Int.castRingHom ℝ) (touchardPoly (N - r + j)))

private def HasNodalRoots (p : Polynomial ℝ) (d : ℕ) (r : ℕ → ℝ) : Prop :=
  p.natDegree = d ∧
    0 < p.leadingCoeff ∧
    (∀ i : ℕ, i + 1 < d → r i < r (i + 1)) ∧
    (∀ i : ℕ, i < d → r i ≤ 0) ∧
    ∀ x : ℝ, p.eval x = 0 ↔ ∃ i : ℕ, i < d ∧ x = r i

private theorem nodal_of_roots (p : Polynomial ℝ) (d : ℕ) (r : ℕ → ℝ)
    (hdeg : p.natDegree = d) (hlc : 0 < p.leadingCoeff)
    (hinc : ∀ i : ℕ, i + 1 < d → r i < r (i + 1))
    (hnonpos : ∀ i : ℕ, i < d → r i ≤ 0)
    (hzero : ∀ i : ℕ, i < d → p.eval (r i) = 0) :
    HasNodalRoots p d r ∧
      p = Polynomial.C p.leadingCoeff *
        ∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C (r i)) := by
  have hmono : ∀ i j : ℕ, i < j → j < d → r i < r j := by
    intro i j hij hjd
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl | hlt
      · exact hinc i hjd
      · exact lt_trans (ih hlt (by omega)) (hinc j hjd)
  have hdvd : ∀ k : ℕ, k ≤ d →
      (∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (r i))) ∣ p := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      rw [Finset.prod_range_succ]
      have hev := hzero k hk
      rw [hq, Polynomial.eval_mul, Polynomial.eval_prod] at hev
      have hpnz : (∏ i ∈ Finset.range k, (r k - r i)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i hi
        rw [Finset.mem_range] at hi
        have := hmono i k hi hk
        linarith
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
      have hqk : q.eval (r k) = 0 := (mul_eq_zero.mp hev).resolve_left hpnz
      obtain ⟨q2, hq2⟩ := Polynomial.dvd_iff_isRoot.mpr hqk
      exact ⟨q2, by rw [hq, hq2]; ring⟩
  obtain ⟨q, hq⟩ := hdvd d le_rfl
  set P := ∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C (r i))
  have hPmon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hPdeg : P.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp
  have hpnz : p ≠ 0 := fun h => by rw [h, Polynomial.leadingCoeff_zero] at hlc; linarith
  have hqnz : q ≠ 0 := fun h => hpnz (by rw [hq, h, mul_zero])
  have hqdeg : q.natDegree = 0 := by
    have := Polynomial.natDegree_mul hPmon.ne_zero hqnz
    rw [← hq, hdeg, hPdeg] at this
    omega
  have hqeq : q = Polynomial.C p.leadingCoeff := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg]
    have hlc_eq : p.leadingCoeff = q.coeff 0 := by
      have h1 := congr_arg Polynomial.leadingCoeff hq
      rw [Polynomial.leadingCoeff_mul, hPmon.leadingCoeff, one_mul] at h1
      rw [h1, Polynomial.leadingCoeff, hqdeg]
    rw [hlc_eq]
  have hfac : p = Polynomial.C p.leadingCoeff * P :=
    hq.trans ((congr_arg (P * ·) hqeq).trans (mul_comm P _))
  refine ⟨⟨hdeg, hlc, hinc, hnonpos, fun x => ?_⟩, hfac⟩
  constructor
  · intro hx
    rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hx
    have hprod := (mul_eq_zero.mp hx).resolve_left (ne_of_gt hlc)
    obtain ⟨i, hi, hxi⟩ := Finset.prod_eq_zero_iff.mp hprod
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hxi
    exact ⟨i, Finset.mem_range.mp hi, by linarith⟩
  · rintro ⟨i, hi, rfl⟩; exact hzero i hi

private theorem nodal_factor {p : Polynomial ℝ} {d : ℕ} {r : ℕ → ℝ} (hp : HasNodalRoots p d r) :
    p = Polynomial.C p.leadingCoeff *
      ∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C (r i)) :=
  (nodal_of_roots p d r hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
    (fun i hi => (hp.2.2.2.2 (r i)).mpr ⟨i, hi, rfl⟩)).2

private theorem nodal_mono {p : Polynomial ℝ} {d : ℕ} {r : ℕ → ℝ} (hp : HasNodalRoots p d r)
    {i j : ℕ} (hij : i < j) (hjd : j < d) : r i < r j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl | hlt
    · exact hp.2.2.1 i hjd
    · exact lt_trans (ih hlt (by omega)) (hp.2.2.1 j hjd)

private theorem nodal_unique {p : Polynomial ℝ} {d : ℕ} {r1 r2 : ℕ → ℝ}
    (h1 : HasNodalRoots p d r1) (h2 : HasNodalRoots p d r2) :
    ∀ i : ℕ, i < d → r1 i = r2 i := by
  have hsub : ∀ (a b : ℕ → ℝ), HasNodalRoots p d a → HasNodalRoots p d b →
      ∀ i : ℕ, i < d → b i ≤ a i := by
    intro a b ha hb i hi
    induction i with
    | zero =>
      obtain ⟨j, hj, heq⟩ := (hb.2.2.2.2 (a 0)).mp ((ha.2.2.2.2 (a 0)).mpr ⟨0, hi, rfl⟩)
      rw [heq]
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact le_rfl
      · exact le_of_lt (nodal_mono hb hpos hj)
    | succ i ih =>
      have hprev : b i < a (i + 1) :=
        lt_of_le_of_lt (ih (by omega)) (ha.2.2.1 i hi)
      obtain ⟨j, hj, heq⟩ :=
        (hb.2.2.2.2 (a (i + 1))).mp ((ha.2.2.2.2 (a (i + 1))).mpr ⟨i + 1, hi, rfl⟩)
      rw [heq]
      have hij : i + 1 ≤ j := by
        by_contra hlt
        have hle : b j ≤ b i := by
          rcases eq_or_lt_of_le (show j ≤ i by omega) with rfl | hlt'
          · exact le_rfl
          · exact le_of_lt (nodal_mono hb hlt' (by omega))
        linarith
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (nodal_mono hb hlt hj)
  exact fun i hi => le_antisymm (hsub r2 r1 h2 h1 i hi) (hsub r1 r2 h1 h2 i hi)

private theorem nodal_sign {p : Polynomial ℝ} {d : ℕ} {r : ℕ → ℝ} (hp : HasNodalRoots p d r)
    (k : ℕ) (hk : k ≤ d) (x : ℝ)
    (hlo : ∀ i : ℕ, i < k → r i < x) (hhi : ∀ i : ℕ, k ≤ i → i < d → x < r i) :
    0 < (-1 : ℝ) ^ (d - k) * p.eval x := by
  have hfac := congr_arg (Polynomial.eval x) (nodal_factor hp)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hfac
  rw [hfac, ← mul_assoc, mul_comm ((-1 : ℝ) ^ (d - k)) p.leadingCoeff, mul_assoc]
  refine mul_pos hp.2.1 ?_
  have hsplit : ∏ i ∈ Finset.range d, (Polynomial.eval x (Polynomial.X - Polynomial.C (r i))) =
      (∏ i ∈ Finset.range k, (x - r i)) * (∏ i ∈ Finset.Ico k d, (x - r i)) := by
    have h1 : ∀ i : ℕ, Polynomial.eval x (Polynomial.X - Polynomial.C (r i)) = x - r i := by
      intro i; simp
    simp_rw [h1]
    rw [Finset.prod_range_mul_prod_Ico _ hk]
  rw [hsplit, mul_comm ((-1 : ℝ) ^ (d - k)), mul_assoc]
  refine mul_pos ?_ ?_
  · exact Finset.prod_pos fun i hi => sub_pos.mpr (hlo i (Finset.mem_range.mp hi))
  · have hcard : (-1 : ℝ) ^ (d - k) = ∏ _i ∈ Finset.Ico k d, (-1 : ℝ) := by
      rw [Finset.prod_const, Nat.card_Ico]
    rw [hcard, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    have := hhi i hi.1 hi.2
    linarith

private theorem exists_root_between {p : Polynomial ℝ} {a b : ℝ} (hab : a < b) (s : ℝ)
    (ha : 0 < s * p.eval a) (hb : s * p.eval b < 0) :
    ∃ c : ℝ, a < c ∧ c < b ∧ p.eval c = 0 := by
  set f : ℝ → ℝ := fun x => s * p.eval x
  have hcont : ContinuousOn f (Set.Icc b a) ∨ ContinuousOn f (Set.Icc a b) :=
    Or.inr (continuous_const.mul p.continuous).continuousOn
  have hf : ContinuousOn (fun x => -f x) (Set.Icc a b) :=
    (continuous_const.mul p.continuous).neg.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (-f a) (-f b) := ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (le_of_lt hab) hf h0
  have _ := hcont
  have hsnz : s ≠ 0 := fun hs => by rw [hs, zero_mul] at ha; linarith
  have hpc : p.eval c = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hfc)).resolve_left hsnz
  have hca : a < c := lt_of_le_of_ne hc.1 fun h => by subst h; rw [hpc, mul_zero] at ha; linarith
  have hcb : c < b := lt_of_le_of_ne hc.2 fun h => by subst h; rw [hpc, mul_zero] at hb; linarith
  exact ⟨c, hca, hcb, hpc⟩

private theorem poly_neg_infty_pos {p : Polynomial ℝ} {d : ℕ} (hdeg : p.natDegree = d)
    (hlc : 0 < p.leadingCoeff) (M : ℝ) :
    ∃ x : ℝ, x < M ∧ 0 < (-1 : ℝ) ^ d * p.eval x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hlc ⊢
    rw [Polynomial.leadingCoeff_C] at hlc
    exact ⟨M - 1, by linarith, by simp [hlc]⟩
  · set B := (∑ i ∈ Finset.range d, |p.coeff i|) / p.leadingCoeff + 1
    set x := min (M - 1) (-B)
    have hxM : x < M := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hBpos : 1 ≤ B := by
      have hnn : 0 ≤ (∑ i ∈ Finset.range d, |p.coeff i|) / p.leadingCoeff :=
        div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (le_of_lt hlc)
      linarith
    have hxneg : x ≤ -B := min_le_right _ _
    have habs : B ≤ -x := by linarith
    have hx1 : 1 ≤ -x := le_trans hBpos habs
    have hsum : p.eval x = p.leadingCoeff * x ^ d + ∑ i ∈ Finset.range d, p.coeff i * x ^ i := by
      rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, add_comm]
      have hlc_d : p.coeff d = p.leadingCoeff := by rw [← hdeg]; rfl
      rw [hlc_d]
    have htail : |∑ i ∈ Finset.range d, p.coeff i * x ^ i| ≤
        (∑ i ∈ Finset.range d, |p.coeff i|) * (-x) ^ (d - 1) := by
      calc
        |∑ i ∈ Finset.range d, p.coeff i * x ^ i| ≤
            ∑ i ∈ Finset.range d, |p.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range d, |p.coeff i| * (-x) ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hxn : x < 0 := by linarith
          rw [abs_mul, abs_pow, abs_of_neg hxn]
        _ ≤ ∑ i ∈ Finset.range d, |p.coeff i| * (-x) ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hx1 (by omega)) (abs_nonneg _)
        _ = (∑ i ∈ Finset.range d, |p.coeff i|) * (-x) ^ (d - 1) := by rw [← Finset.sum_mul]
    have hmain : (-1 : ℝ) ^ d * (p.leadingCoeff * x ^ d) = p.leadingCoeff * (-x) ^ d := by
      have hnx : (-1 : ℝ) ^ d * x ^ d = (-x) ^ d := by rw [← mul_pow]; ring
      calc (-1 : ℝ) ^ d * (p.leadingCoeff * x ^ d)
          = p.leadingCoeff * ((-1 : ℝ) ^ d * x ^ d) := by ring
        _ = p.leadingCoeff * (-x) ^ d := by rw [hnx]
    have hpow : (-x) ^ d = (-x) * (-x) ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    have hdom : (∑ i ∈ Finset.range d, |p.coeff i|) < p.leadingCoeff * (-x) := by
      have h1 : B * p.leadingCoeff ≤ (-x) * p.leadingCoeff :=
        mul_le_mul_of_nonneg_right habs (le_of_lt hlc)
      have h2 : B * p.leadingCoeff = (∑ i ∈ Finset.range d, |p.coeff i|) + p.leadingCoeff := by
        dsimp [B]; field_simp [ne_of_gt hlc]
      linarith
    have hpm1 : 0 < (-x) ^ (d - 1) := pow_pos (by linarith) _
    have hlt : |(-1 : ℝ) ^ d * ∑ i ∈ Finset.range d, p.coeff i * x ^ i| <
        p.leadingCoeff * (-x) ^ d := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, hpow]
      have := mul_lt_mul_of_pos_right hdom hpm1
      linarith
    refine ⟨x, hxM, ?_⟩
    rw [hsum, mul_add, hmain]
    have := neg_abs_le ((-1 : ℝ) ^ d * ∑ i ∈ Finset.range d, p.coeff i * x ^ i)
    linarith

private theorem nodal_add_step {f g : Polynomial ℝ} {d : ℕ} {a b : ℕ → ℝ}
    (hf : HasNodalRoots f d a) (hg : HasNodalRoots g (d + 1) b)
    (hba : ∀ k : ℕ, k < d → b k < a k)
    (hab : ∀ k : ℕ, k < d → a k ≤ b (k + 1)) :
    ∃ c : ℕ → ℝ, HasNodalRoots (f + g) (d + 1) c ∧
      c 0 < b 0 ∧
      (∀ k : ℕ, k < d → a k ≤ c (k + 1) ∧ c (k + 1) ≤ b (k + 1)) ∧
      (∀ k : ℕ, k < d → a k < b (k + 1) → a k < c (k + 1) ∧ c (k + 1) < b (k + 1)) := by
  have hdeg : (f + g).natDegree = d + 1 := by
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hf.1, hg.1]; omega),
      hg.1]
  have hlc : 0 < (f + g).leadingCoeff := by
    rw [Polynomial.leadingCoeff_add_of_degree_lt
      (Polynomial.degree_lt_degree (by rw [hf.1, hg.1]; omega))]
    exact hg.2.1
  have hc0 : ∃ x : ℝ, x < b 0 ∧ (f + g).eval x = 0 := by
    obtain ⟨L, hL, hLpos⟩ := poly_neg_infty_pos hdeg hlc (b 0)
    have hgb0 : g.eval (b 0) = 0 := (hg.2.2.2.2 (b 0)).mpr ⟨0, by omega, rfl⟩
    have hfb0 : 0 < (-1 : ℝ) ^ d * f.eval (b 0) :=
      nodal_sign hf 0 (by omega) (b 0) (by intro i hi; omega) fun i _ hi =>
        lt_of_lt_of_le (hba 0 (by omega))
          (if hi0 : i = 0 then hi0 ▸ le_rfl else le_of_lt (nodal_mono hf (by omega) hi))
    have hneg : (-1 : ℝ) ^ (d + 1) * (f + g).eval (b 0) < 0 := by
      rw [Polynomial.eval_add, hgb0, add_zero, pow_succ]
      linarith
    obtain ⟨x, _, hxb, hx0⟩ := exists_root_between hL ((-1 : ℝ) ^ (d + 1)) hLpos hneg
    exact ⟨x, hxb, hx0⟩
  have hck : ∀ k : ℕ, k < d →
      ∃ x : ℝ, a k ≤ x ∧ x ≤ b (k + 1) ∧
        (a k < b (k + 1) → a k < x ∧ x < b (k + 1)) ∧ (f + g).eval x = 0 := by
    intro k hk
    rcases eq_or_lt_of_le (hab k hk) with heq | hlt
    · refine ⟨b (k + 1), le_of_eq heq, le_rfl, fun h => absurd heq (ne_of_lt h), ?_⟩
      rw [Polynomial.eval_add, ← heq, (hf.2.2.2.2 (a k)).mpr ⟨k, hk, rfl⟩,
        heq, (hg.2.2.2.2 (b (k + 1))).mpr ⟨k + 1, by omega, rfl⟩, add_zero]
    · have hfak : f.eval (a k) = 0 := (hf.2.2.2.2 (a k)).mpr ⟨k, hk, rfl⟩
      have hgak : 0 < (-1 : ℝ) ^ (d + 1 - (k + 1)) * g.eval (a k) :=
        nodal_sign hg (k + 1) (by omega) (a k)
          (fun i hi => lt_of_le_of_lt
            (if hik : i = k then hik ▸ le_rfl else le_of_lt (nodal_mono hg (by omega) (by omega)))
            (hba k hk))
          (fun i hi hid => lt_of_lt_of_le hlt
            (if hik : i = k + 1 then hik ▸ le_rfl else le_of_lt (nodal_mono hg (by omega) hid)))
      have hgbk : g.eval (b (k + 1)) = 0 := (hg.2.2.2.2 (b (k + 1))).mpr ⟨k + 1, by omega, rfl⟩
      have hfbk : 0 < (-1 : ℝ) ^ (d - (k + 1)) * f.eval (b (k + 1)) :=
        nodal_sign hf (k + 1) (by omega) (b (k + 1))
          (fun i hi => lt_of_le_of_lt
            (if hik : i = k then hik ▸ le_rfl else le_of_lt (nodal_mono hf (by omega) hk)) hlt)
          (fun i hi hid => lt_of_lt_of_le (hba (k + 1) (by omega))
            (if hik : i = k + 1 then hik ▸ le_rfl else le_of_lt (nodal_mono hf (by omega) hid)))
      have hpa : 0 < (-1 : ℝ) ^ (d - k) * (f + g).eval (a k) := by
        rw [Polynomial.eval_add, hfak, zero_add, show d - k = d + 1 - (k + 1) by omega]
        exact hgak
      have hpb : (-1 : ℝ) ^ (d - k) * (f + g).eval (b (k + 1)) < 0 := by
        rw [Polynomial.eval_add, hgbk, add_zero,
          show d - k = (d - (k + 1)) + 1 by omega, pow_succ]
        linarith
      obtain ⟨x, hax, hxb, hx0⟩ := exists_root_between hlt ((-1 : ℝ) ^ (d - k)) hpa hpb
      exact ⟨x, le_of_lt hax, le_of_lt hxb, fun _ => ⟨hax, hxb⟩, hx0⟩
  have hex : ∀ i : ℕ, ∃ x : ℝ,
      (i = 0 → x < b 0 ∧ (f + g).eval x = 0) ∧
      (∀ k : ℕ, i = k + 1 → k < d →
        a k ≤ x ∧ x ≤ b (k + 1) ∧
          (a k < b (k + 1) → a k < x ∧ x < b (k + 1)) ∧ (f + g).eval x = 0) := by
    intro i
    rcases i with _ | k
    · obtain ⟨x, h1, h2⟩ := hc0
      exact ⟨x, fun _ => ⟨h1, h2⟩, fun k hk => by omega⟩
    · by_cases hk : k < d
      · obtain ⟨x, h1, h2, h3, h4⟩ := hck k hk
        exact ⟨x, fun h => by omega, fun k' hk' _ => by
          obtain rfl : k' = k := by omega
          exact ⟨h1, h2, h3, h4⟩⟩
      · exact ⟨0, fun h => by omega, fun k' hk' hk'd => by omega⟩
  choose c hc using hex
  have hc0' := (hc 0).1 rfl
  have hck' : ∀ k : ℕ, k < d →
      a k ≤ c (k + 1) ∧ c (k + 1) ≤ b (k + 1) ∧
        (a k < b (k + 1) → a k < c (k + 1) ∧ c (k + 1) < b (k + 1)) ∧
        (f + g).eval (c (k + 1)) = 0 := fun k hk => (hc (k + 1)).2 k rfl hk
  have hinc : ∀ i : ℕ, i + 1 < d + 1 → c i < c (i + 1) := by
    intro i hi
    rcases i with _ | k
    · exact lt_of_lt_of_le (lt_trans hc0'.1 (hba 0 (by omega))) (hck' 0 (by omega)).1
    · exact lt_of_le_of_lt (hck' k (by omega)).2.1
        (lt_of_lt_of_le (hba (k + 1) (by omega)) (hck' (k + 1) (by omega)).1)
  have hnp : ∀ i : ℕ, i < d + 1 → c i ≤ 0 := by
    intro i hi
    rcases i with _ | k
    · exact le_of_lt (lt_of_lt_of_le hc0'.1 (hg.2.2.2.1 0 (by omega)))
    · exact le_trans (hck' k (by omega)).2.1 (hg.2.2.2.1 (k + 1) hi)
  have hzr : ∀ i : ℕ, i < d + 1 → (f + g).eval (c i) = 0 := by
    intro i hi
    rcases i with _ | k
    · exact hc0'.2
    · exact (hck' k (by omega)).2.2.2
  refine ⟨c, (nodal_of_roots (f + g) (d + 1) c hdeg hlc hinc hnp hzr).1, hc0'.1,
    fun k hk => ⟨(hck' k hk).1, (hck' k hk).2.1⟩,
    fun k hk hlt => (hck' k hk).2.2.1 hlt⟩

private theorem nodal_mul_X {f : Polynomial ℝ} {d : ℕ} {a : ℕ → ℝ}
    (hf : HasNodalRoots f d a) (hneg : ∀ i : ℕ, i < d → a i < 0) :
    HasNodalRoots (Polynomial.X * f) (d + 1) (fun i => if i < d then a i else 0) := by
  have hfnz : f ≠ 0 := fun h => by
    have := hf.2.1; rw [h, Polynomial.leadingCoeff_zero] at this; linarith
  have hdeg : (Polynomial.X * f).natDegree = d + 1 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hfnz, Polynomial.natDegree_X, hf.1, add_comm]
  have hlc : 0 < (Polynomial.X * f).leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul]; exact hf.2.1
  set b : ℕ → ℝ := fun i => if i < d then a i else 0
  have hinc : ∀ i : ℕ, i + 1 < d + 1 → b i < b (i + 1) := by
    intro i hi
    dsimp [b]
    rw [if_pos (by omega)]
    split_ifs with h
    · exact hf.2.2.1 i h
    · exact hneg i (by omega)
  have hnp : ∀ i : ℕ, i < d + 1 → b i ≤ 0 := by
    intro i hi; dsimp [b]; split_ifs with h
    · exact le_of_lt (hneg i h)
    · exact le_rfl
  have hzr : ∀ i : ℕ, i < d + 1 → (Polynomial.X * f).eval (b i) = 0 := by
    intro i hi
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    dsimp [b]
    split_ifs with h
    · rw [(hf.2.2.2.2 (a i)).mpr ⟨i, h, rfl⟩, mul_zero]
    · rw [zero_mul]
  exact (nodal_of_roots _ (d + 1) b hdeg hlc hinc hnp hzr).1

private theorem general_pascal_nodal (P : ℕ → ℕ → Polynomial ℝ) (d0 : ℕ)
    (hbase : ∃ a0 a1 : ℕ → ℝ,
      HasNodalRoots (P 1 0) d0 a0 ∧ HasNodalRoots (P 1 1) d0 a1 ∧
      (∀ k : ℕ, k < d0 → a1 k < a0 k) ∧
      (∀ k : ℕ, k + 1 < d0 → a0 k < a1 (k + 1)))
    (hmul : ∀ N : ℕ, 1 ≤ N → P (N + 1) 0 = Polynomial.X * P N N)
    (hstep : ∀ N r : ℕ, 1 ≤ N → r ≤ N → P (N + 1) (r + 1) = P N r + P (N + 1) r)
    (heval0 : ∀ N : ℕ, 1 ≤ N → (P N N).eval 0 ≠ 0) :
    ∀ N : ℕ, 1 ≤ N → ∃ a : ℕ → ℕ → ℝ,
      (∀ r : ℕ, r ≤ N → HasNodalRoots (P N r) (d0 + N - 1) (a r)) ∧
      (∀ i j : ℕ, i ≤ j → j ≤ N →
        (∀ k : ℕ, k < d0 + N - 1 → a j k ≤ a i k) ∧
        (∀ k : ℕ, k + 1 < d0 + N - 1 → a i k ≤ a j (k + 1))) ∧
      (∀ i j : ℕ, i < j → j ≤ N →
        (∀ k : ℕ, k < d0 + N - 1 → a i k < 0 → a j k < a i k) ∧
        (∀ k : ℕ, k + 1 < d0 + N - 1 → a i k < a j (k + 1))) := by
  intro N hN
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
  clear hN
  induction M with
  | zero =>
    obtain ⟨a0, a1, h0, h1, h10, h01⟩ := hbase
    refine ⟨fun r => if r = 0 then a0 else a1, ?_, ?_, ?_⟩
    · intro r hr
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · simpa using h0
      · simpa using h1
    · intro i j hij hj
      rcases (show (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ _ => le_rfl, fun k hk => le_of_lt (h0.2.2.1 k (by simpa using hk))⟩
      · exact ⟨fun k hk => le_of_lt (h10 k (by simpa using hk)),
          fun k hk => le_of_lt (h01 k (by simpa using hk))⟩
      · exact ⟨fun _ _ => le_rfl, fun k hk => le_of_lt (h1.2.2.1 k (by simpa using hk))⟩
    · intro i j hij hj
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      exact ⟨fun k hk _ => h10 k (by simpa using hk),
        fun k hk => h01 k (by simpa using hk)⟩
  | succ M ih =>
    set N := M + 1
    set d := d0 + M
    have hd : d0 + N - 1 = d := by omega
    have hd1 : d0 + (N + 1) - 1 = d + 1 := by omega
    obtain ⟨a, ha, hweak, hstrict⟩ := ih
    simp only [hd] at ha hweak hstrict
    simp only [hd1]
    have haN_neg : ∀ k : ℕ, k < d → a N k < 0 := fun k hk =>
      lt_of_le_of_ne ((ha N le_rfl).2.2.2.1 k hk) fun h0 =>
        heval0 N (by omega) (((ha N le_rfl).2.2.2.2 0).mpr ⟨k, hk, h0.symm⟩)
    have hsub : ∀ R : ℕ, R ≤ N + 1 → ∃ b : ℕ → ℕ → ℝ,
        (∀ s : ℕ, s ≤ R → HasNodalRoots (P (N + 1) s) (d + 1) (b s)) ∧
        (∀ s : ℕ, s ≤ R → ∀ k : ℕ, k < d → b s k ≤ a N k) ∧
        (∀ s : ℕ, 1 ≤ s → s ≤ R → ∀ k : ℕ, k < d → a (s - 1) k ≤ b s (k + 1)) ∧
        (∀ i : ℕ, R ≤ i → i ≤ N → ∀ k : ℕ, k < d →
          b R k ≤ a i k ∧ (i < N ∨ 1 ≤ R → b R k < a i k) ∧ a i k ≤ b R (k + 1)) ∧
        (∀ s t : ℕ, s ≤ t → t ≤ R →
          (∀ k : ℕ, k < d + 1 → b t k ≤ b s k) ∧
          (∀ k : ℕ, k < d → b s k ≤ b t (k + 1))) ∧
        (∀ s t : ℕ, s < t → t ≤ R →
          (∀ k : ℕ, k < d + 1 → b s k < 0 → b t k < b s k) ∧
          (∀ k : ℕ, k < d → b s k < b t (k + 1))) := by
      intro R hR
      induction R with
      | zero =>
        set b0 : ℕ → ℝ := fun k => if k < d then a N k else 0
        have hb0 : HasNodalRoots (P (N + 1) 0) (d + 1) b0 := by
          rw [hmul N (by omega)]
          exact nodal_mul_X (ha N le_rfl) haN_neg
        have h0a : ∀ s : ℕ, s ≤ 0 → HasNodalRoots (P (N + 1) s) (d + 1) b0 := fun s hs => by
          rw [Nat.le_zero.mp hs]; exact hb0
        have h0b : ∀ s : ℕ, s ≤ 0 → ∀ k : ℕ, k < d → b0 k ≤ a N k := fun _ _ k hk => by
          dsimp [b0]; rw [if_pos hk]
        have h0c : ∀ s : ℕ, 1 ≤ s → s ≤ 0 → ∀ k : ℕ, k < d → a (s - 1) k ≤ b0 (k + 1) :=
          fun _ h1 h2 => absurd (le_trans h1 h2) (by omega)
        refine ⟨fun _ => b0, h0a, h0b, h0c, ?_, ?_, fun _ _ hst ht => by omega⟩
        · intro i _ hiN k hk
          refine ⟨by dsimp [b0]; rw [if_pos hk]; exact (hweak i N hiN le_rfl).1 k hk,
            fun hor => ?_, ?_⟩
          · have hiN' : i < N := by omega
            dsimp [b0]; rw [if_pos hk]
            by_cases haik : a i k < 0
            · exact (hstrict i N hiN' le_rfl).1 k hk haik
            · have ha0 : a i k = 0 := le_antisymm ((ha i hiN).2.2.2.1 k hk) (by linarith)
              rw [ha0]; exact haN_neg k hk
          · dsimp [b0]
            split_ifs with hk1
            · exact (hweak i N hiN le_rfl).2 k hk1
            · exact (ha i hiN).2.2.2.1 k hk
        · intro s t _ _
          exact ⟨fun _ _ => le_rfl, fun k hk => le_of_lt (hb0.2.2.1 k (by omega))⟩
      | succ R ihR =>
        obtain ⟨b, hb, hbN, hpa, hbi, hbw, hbs⟩ := ihR (by omega)
        have hRN : R ≤ N := by omega
        have hba : ∀ k : ℕ, k < d → b R k < a R k := fun k hk =>
          (hbi R le_rfl hRN k hk).2.1 (by omega)
        have hab : ∀ k : ℕ, k < d → a R k ≤ b R (k + 1) := fun k hk =>
          (hbi R le_rfl hRN k hk).2.2
        obtain ⟨c, hc, hc0, hcmid, hcstr⟩ := nodal_add_step (ha R hRN) (hb R le_rfl) hba hab
        rw [← hstep N R (by omega) hRN] at hc
        have hcle : ∀ k : ℕ, k < d + 1 → c k ≤ b R k := fun k hk => by
          rcases k with _ | k
          · exact le_of_lt hc0
          · exact (hcmid k (by omega)).2
        set b' : ℕ → ℕ → ℝ := fun s => if s ≤ R then b s else c
        have hb'R : ∀ s : ℕ, s ≤ R → b' s = b s := fun s hs => if_pos hs
        have hb'top : b' (R + 1) = c := if_neg (by omega)
        refine ⟨b', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hs
          rcases eq_or_lt_of_le hs with rfl | hlt
          · rwa [hb'top]
          · rw [hb'R s (by omega)]; exact hb s (by omega)
        · intro s hs k hk
          rcases eq_or_lt_of_le hs with rfl | hlt
          · rw [hb'top]; exact le_trans (hcle k (by omega)) (hbN R le_rfl k hk)
          · rw [hb'R s (by omega)]; exact hbN s (by omega) k hk
        · intro s hs1 hs k hk
          rcases eq_or_lt_of_le hs with rfl | hlt
          · rw [hb'top, Nat.add_sub_cancel]; exact (hcmid k hk).1
          · rw [hb'R s (by omega)]; exact hpa s hs1 (by omega) k hk
        · intro i hi hiN k hk
          rw [hb'top]
          have hRi : R < i := by omega
          have h1 : c k ≤ b R k := hcle k (by omega)
          have hca : c k < a i k := by
            by_cases hor : i < N ∨ 1 ≤ R
            · exact lt_of_le_of_lt h1 ((hbi i (by omega) hiN k hk).2.1 hor)
            · have hR0 : R = 0 := by omega
              have hiN0 : i = N := by omega
              have hNpos : 0 < N := by omega
              have hb0eq : ∀ j : ℕ, j < d → b R j = a N j := fun j hj => by
                subst hR0
                have hm0 := nodal_unique (hb 0 le_rfl)
                  (by rw [hmul N (by omega)]; exact nodal_mul_X (ha N le_rfl) haN_neg)
                  j (by omega)
                rwa [if_pos hj] at hm0
              rw [hiN0, ← hb0eq k hk]
              rcases k with _ | k'
              · exact hc0
              · refine (hcstr k' (by omega) ?_).2
                rw [hb0eq (k' + 1) hk, hR0]
                exact (hstrict 0 N hNpos le_rfl).2 k' hk
          have h3 : a i k ≤ a R k := (hweak R i (by omega) hiN).1 k hk
          have h4 : a R k ≤ c (k + 1) := (hcmid k hk).1
          exact ⟨le_of_lt hca, fun _ => hca, le_trans h3 h4⟩
        · intro s t hst ht
          rcases eq_or_lt_of_le ht with rfl | hlt
          · rcases eq_or_lt_of_le hst with rfl | hst'
            · rw [hb'top]
              exact ⟨fun _ _ => le_rfl, fun k hk => le_of_lt (hc.2.2.1 k (by omega))⟩
            · have hsR : s ≤ R := by omega
              rw [hb'R s hsR, hb'top]
              refine ⟨fun k hk => le_trans (hcle k hk) ((hbw s R hsR le_rfl).1 k hk),
                fun k hk => ?_⟩
              calc
                b s k ≤ a N k := hbN s hsR k hk
                _ ≤ a R k := (hweak R N hRN le_rfl).1 k hk
                _ ≤ c (k + 1) := (hcmid k hk).1
          · rw [hb'R s (by omega), hb'R t (by omega)]
            exact hbw s t hst (by omega)
        · intro s t hst ht
          rcases eq_or_lt_of_le ht with rfl | hlt
          · have hsR : s ≤ R := by omega
            rw [hb'R s hsR, hb'top]
            have hstrict_mid : ∀ k : ℕ, k < d → b R (k + 1) < 0 → a R k < b R (k + 1) := by
              intro k hk hneg
              refine lt_of_le_of_ne (hab k hk) fun heq => ?_
              rcases Nat.eq_zero_or_pos R with rfl | hRpos
              · have hb0eq : b 0 (k + 1) = if k + 1 < d then a N (k + 1) else 0 :=
                  nodal_unique (hb 0 le_rfl)
                    (by rw [hmul N (by omega)]; exact nodal_mul_X (ha N le_rfl) haN_neg)
                    (k + 1) (by omega)
                rw [hb0eq] at hneg heq
                split_ifs at hneg heq with hk1
                · have hlt' : a 0 k < a N (k + 1) :=
                    (hstrict 0 N (by omega) le_rfl).2 k hk1
                  linarith
                · linarith
              · have hprev2 : a (R - 1) k ≤ b R (k + 1) := hpa R hRpos le_rfl k hk
                have haRlt : a R k < a (R - 1) k :=
                  (hstrict (R - 1) R (by omega) hRN).1 k hk (lt_of_le_of_lt hprev2 hneg)
                linarith
            refine ⟨fun k hk hsneg => ?_, fun k hk => ?_⟩
            · rcases eq_or_lt_of_le hsR with rfl | hsR'
              · rcases k with _ | k
                · exact hc0
                · exact (hcstr k (by omega) (hstrict_mid k (by omega) hsneg)).2
              · exact lt_of_le_of_lt (hcle k hk) ((hbs s R hsR' le_rfl).1 k hk hsneg)
            · have hbsc : b s k ≤ a R k :=
                le_trans (hbN s hsR k hk) ((hweak R N hRN le_rfl).1 k hk)
              rcases eq_or_lt_of_le hRN with hRNeq | hRN'
              · rcases eq_or_lt_of_le hsR with rfl | hsR'
                · exact lt_of_lt_of_le (hba k hk) (hcmid k hk).1
                · by_cases hneg1 : b R (k + 1) < 0
                  · exact lt_of_le_of_lt hbsc (hcstr k hk (hstrict_mid k hk hneg1)).1
                  · have hb0 : b R (k + 1) = 0 :=
                      le_antisymm ((hb R le_rfl).2.2.2.1 (k + 1) (by omega)) (by linarith)
                    have haNlt : a R k < b R (k + 1) := by rw [hb0, hRNeq]; exact haN_neg k hk
                    exact lt_of_le_of_lt hbsc (hcstr k hk haNlt).1
              · have haNlt : a N k < a R k := by
                  by_cases haRk : a R k < 0
                  · exact (hstrict R N hRN' le_rfl).1 k hk haRk
                  · have ha0 : a R k = 0 :=
                      le_antisymm ((ha R hRN).2.2.2.1 k hk) (by linarith)
                    rw [ha0]; exact haN_neg k hk
                exact lt_of_lt_of_le (lt_of_le_of_lt (hbN s hsR k hk) haNlt) (hcmid k hk).1
          · rw [hb'R s (by omega), hb'R t (by omega)]
            exact hbs s t hst (by omega)
    obtain ⟨b, hb, _, _, _, hbw, hbs⟩ := hsub (N + 1) le_rfl
    have hdeq : d + 1 = d0 + (N + 1) - 1 := by omega
    refine ⟨b, ?_, ?_, ?_⟩
    · intro r hr; exact hdeq ▸ hb r hr
    · intro s t hst ht
      exact ⟨fun k hk => (hbw s t hst ht).1 k (by omega),
        fun k hk => (hbw s t hst ht).2 k (by omega)⟩
    · intro s t hst ht
      exact ⟨fun k hk hn => (hbs s t hst ht).1 k (by omega) hn,
        fun k hk => (hbs s t hst ht).2 k (by omega)⟩

private theorem pascalPencil_mul_X (s : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    pascalPencil s (N + 1) 0 = Polynomial.X * pascalPencil s N N := by
  unfold pascalPencil
  simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one, map_one,
    one_mul, Nat.sub_zero, add_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    Nat.sub_self, zero_add]
  have hA := congr_arg (Polynomial.map (Int.castRingHom ℝ)) (shiftedRev_binomial_recurrence N hN)
  change Polynomial.map (Int.castRingHom ℝ) (revRowPoly N) = _ at hA
  have hB := congr_arg (Polynomial.map (Int.castRingHom ℝ)) (touchardPoly_binomial_recurrence N)
  simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sum] at hA hB
  rw [hA, hB]
  have hsh : ∀ j : ℕ, Polynomial.map (Int.castRingHom ℝ) (shiftedRev j) =
      if j = 0 then 0 else Polynomial.map (Int.castRingHom ℝ) (revRowPoly (j - 1)) := by
    intro j; rcases j with _ | j <;> simp [shiftedRev]
  simp_rw [hsh, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [eq_intCast, Int.cast_natCast, Polynomial.map_natCast, Polynomial.C_eq_natCast]; ring

private theorem pascalPencil_pascal (s : ℝ) {N r : ℕ} (hr : r ≤ N) :
    pascalPencil s (N + 1) (r + 1) = pascalPencil s N r + pascalPencil s (N + 1) r := by
  set seq : ℕ → Polynomial ℝ := fun m =>
    (if m = 0 then 0 else Polynomial.map (Int.castRingHom ℝ) (revRowPoly (m - 1))) +
      Polynomial.C s * Polynomial.map (Int.castRingHom ℝ) (touchardPoly m)
  have hdef : ∀ M t : ℕ, pascalPencil s M t =
      ∑ j ∈ Finset.range (t + 1), Polynomial.C (Nat.choose t j : ℝ) * seq (M - t + j) :=
    fun _ _ => rfl
  rw [hdef, hdef, hdef, Nat.add_sub_add_right]
  have hidx : ∀ j : ℕ, N + 1 - r + j = N - r + (j + 1) := fun j => by omega
  simp_rw [hidx]
  conv_lhs => rw [Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ _ r]
  conv_rhs => rw [Finset.sum_range_succ' _ r, Finset.sum_range_succ _ r]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, map_one, one_mul, add_zero]
  have hmid :
      (∑ j ∈ Finset.range r, Polynomial.C (Nat.choose r (j + 1) : ℝ) * seq (N - r + (j + 1))) +
        (∑ j ∈ Finset.range r, Polynomial.C (Nat.choose r j : ℝ) * seq (N - r + (j + 1))) =
      ∑ j ∈ Finset.range r,
        Polynomial.C (Nat.choose (r + 1) (j + 1) : ℝ) * seq (N - r + (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, map_add]
    ring
  rw [← hmid]
  abel

private theorem pascalPencil_eval_zero_pos {s : ℝ} (hs : 0 ≤ s) {N : ℕ} (hN : 1 ≤ N) :
    0 < (pascalPencil s N N).eval 0 := by
  unfold pascalPencil
  simp only [Nat.sub_self, zero_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_C]
  have hA0 : ∀ j : ℕ,
      (if j = 0 then (0 : Polynomial ℝ)
        else Polynomial.map (Int.castRingHom ℝ) (revRowPoly (j - 1))).eval 0 =
        if j = 1 then 1 else 0 := by
    intro j
    rcases j with _ | _ | j
    · simp
    · simp [revRowPoly, revT]
    · change (Polynomial.map (Int.castRingHom ℝ) (revRowPoly (j + 1))).eval 0 = 0
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, coeff_revRowPoly]
      simp [revT]
  have hB0 : ∀ j : ℕ,
      (Polynomial.map (Int.castRingHom ℝ) (touchardPoly j)).eval 0 =
        if j = 0 then 1 else 0 := by
    intro j
    rcases j with _ | j
    · simp [touchardPoly]
    · rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, coeff_touchardPoly]; simp
  simp_rw [hA0, hB0]
  have hsum : ∑ j ∈ Finset.range (N + 1),
      (Nat.choose N j : ℝ) * ((if j = 1 then (1 : ℝ) else 0) + s * if j = 0 then 1 else 0) =
      (N : ℝ) + s := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_range, show 1 < N + 1 by omega, show 0 < N + 1 by omega,
      ↓reduceIte, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [hsum]
  have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private theorem pascalPencil_zero_nodal (N : ℕ) (hN : 1 ≤ N) :
    ∃ a : ℕ → ℕ → ℝ,
      (∀ r : ℕ, r ≤ N → HasNodalRoots (pascalPencil 0 N r) (N - 1) (a r)) ∧
      (∀ i j : ℕ, i < j → j ≤ N →
        (∀ k : ℕ, k < N - 1 → a i k < 0 → a j k < a i k) ∧
        (∀ k : ℕ, k + 1 < N - 1 → a i k < a j (k + 1))) := by
  have hbase : ∃ a0 a1 : ℕ → ℝ,
      HasNodalRoots (pascalPencil 0 1 0) 0 a0 ∧ HasNodalRoots (pascalPencil 0 1 1) 0 a1 ∧
      (∀ k : ℕ, k < 0 → a1 k < a0 k) ∧ (∀ k : ℕ, k + 1 < 0 → a0 k < a1 (k + 1)) := by
    have hp0 : pascalPencil 0 1 0 = 1 := by simp [pascalPencil, revRowPoly, revT]
    have hp1 : pascalPencil 0 1 1 = 1 := by
      simp [pascalPencil, Finset.sum_range_succ, revRowPoly, revT]
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, by simp, by simp⟩
    · rw [hp0]; exact (nodal_of_roots 1 0 _ (by simp) (by simp) (by simp) (by simp) (by simp)).1
    · rw [hp1]; exact (nodal_of_roots 1 0 _ (by simp) (by simp) (by simp) (by simp) (by simp)).1
  obtain ⟨a, ha, _, hs⟩ := general_pascal_nodal (pascalPencil 0) 0 hbase
    (fun M hM => pascalPencil_mul_X 0 hM)
    (fun M r _ hr => pascalPencil_pascal 0 hr)
    (fun M hM => ne_of_gt (pascalPencil_eval_zero_pos le_rfl hM)) N hN
  simp only [zero_add] at ha hs
  exact ⟨a, ha, hs⟩

private theorem pascalPencil_pos_nodal {s : ℝ} (hs : 0 < s) (N : ℕ) (hN : 1 ≤ N) :
    ∃ a : ℕ → ℕ → ℝ,
      (∀ r : ℕ, r ≤ N → HasNodalRoots (pascalPencil s N r) N (a r)) ∧
      (∀ i j : ℕ, i < j → j ≤ N →
        (∀ k : ℕ, k < N → a i k < 0 → a j k < a i k) ∧
        (∀ k : ℕ, k + 1 < N → a i k < a j (k + 1))) := by
  have hbase : ∃ a0 a1 : ℕ → ℝ,
      HasNodalRoots (pascalPencil s 1 0) 1 a0 ∧ HasNodalRoots (pascalPencil s 1 1) 1 a1 ∧
      (∀ k : ℕ, k < 1 → a1 k < a0 k) ∧ (∀ k : ℕ, k + 1 < 1 → a0 k < a1 (k + 1)) := by
    have hp0 : pascalPencil s 1 0 = Polynomial.C s * Polynomial.X + 1 := by
      simp [pascalPencil, revRowPoly, revT, touchardPoly, Finset.sum_range_succ,
        Nat.stirlingSecond, add_comm]
    have hp1 : pascalPencil s 1 1 = Polynomial.C s * Polynomial.X + Polynomial.C (1 + s) := by
      simp [pascalPencil, Finset.sum_range_succ, revRowPoly, revT, touchardPoly,
        Nat.stirlingSecond]
      ring
    have hsnz : s ≠ 0 := ne_of_gt hs
    have hd0 : (Polynomial.C s * Polynomial.X + 1).natDegree = 1 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;>
        simp [Polynomial.natDegree_C_mul_X _ hsnz]
    have hlc0 : 0 < (Polynomial.C s * Polynomial.X + 1).leadingCoeff := by
      have hlt0 : (1 : Polynomial ℝ).degree < (Polynomial.C s * Polynomial.X).degree := by
        simp [Polynomial.degree_C_mul_X hsnz]
      rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt hlt0, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
      exact hs
    have hd1 : (Polynomial.C s * Polynomial.X + Polynomial.C (1 + s)).natDegree = 1 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;>
        simp [Polynomial.natDegree_C_mul_X _ hsnz]
    have hlc1 : 0 < (Polynomial.C s * Polynomial.X + Polynomial.C (1 + s)).leadingCoeff := by
      have hdeg_lt : (Polynomial.C (1 + s)).degree < (Polynomial.C s * Polynomial.X).degree :=
        lt_of_le_of_lt Polynomial.degree_C_le (by simp [Polynomial.degree_C_mul_X hsnz])
      rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt hdeg_lt, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
      exact hs
    refine ⟨fun _ => -(1 / s), fun _ => -((1 + s) / s), ?_, ?_, ?_, by simp⟩
    · rw [hp0]
      refine (nodal_of_roots _ 1 _ hd0 hlc0 (by simp)
        (fun _ _ => by linarith [div_pos one_pos hs]) fun _ _ => ?_).1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      rw [mul_neg, mul_one_div_cancel hsnz, neg_add_cancel]
    · rw [hp1]
      refine (nodal_of_roots _ 1 _ hd1 hlc1 (by simp)
        (fun _ _ => by linarith [div_pos (by linarith : 0 < 1 + s) hs]) fun _ _ => ?_).1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [mul_neg, mul_div_cancel₀ _ hsnz, neg_add_cancel]
    · intro _ _
      have : 1 / s < (1 + s) / s := div_lt_div_of_pos_right (by linarith) hs
      linarith
  obtain ⟨a, ha, _, hs'⟩ := general_pascal_nodal (pascalPencil s) 1 hbase
    (fun M hM => pascalPencil_mul_X s hM)
    (fun M r _ hr => pascalPencil_pascal s hr)
    (fun M hM => ne_of_gt (pascalPencil_eval_zero_pos (le_of_lt hs) hM)) N hN
  have heq : 1 + N - 1 = N := by omega
  simp only [heq] at ha hs'
  exact ⟨a, ha, hs'⟩

/-- Every polynomial `pascalPencil s N r` (`s ≥ 0`, `N ≥ 1`, `0 ≤ r ≤ N`) in the one-parameter
Meijer-Bala-Touchard Pascal pencil is separable, splits completely over `ℝ`, and has all real
roots in `(-∞, 0]` (and strictly in `(-∞, 0)` at the right edge `r = N`). -/
theorem pascalPencil_real_rooted {s : ℝ} (hs : 0 ≤ s) {N r : ℕ} (hN : 1 ≤ N) (hr : r ≤ N) :
    Polynomial.Splits (pascalPencil s N r) ∧
      (pascalPencil s N r).Separable ∧
      (∀ y : ℝ, (pascalPencil s N r).eval y = 0 → y ≤ 0) ∧
      (r = N → ∀ y : ℝ, (pascalPencil s N r).eval y = 0 → y < 0) := by
  have hnod : ∃ d : ℕ, ∃ a : ℕ → ℝ, HasNodalRoots (pascalPencil s N r) d a := by
    rcases eq_or_lt_of_le hs with rfl | hpos
    · obtain ⟨a, ha, _⟩ := pascalPencil_zero_nodal N hN
      exact ⟨N - 1, a r, ha r hr⟩
    · obtain ⟨a, ha, _⟩ := pascalPencil_pos_nodal hpos N hN
      exact ⟨N, a r, ha r hr⟩
  obtain ⟨d, a, hda⟩ := hnod
  have hfac := nodal_factor hda
  have hsp : Polynomial.Splits (pascalPencil s N r) := by
    rw [hfac]
    exact Polynomial.Splits.mul (Polynomial.Splits.C _)
      (Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C _)
  have hsep : (pascalPencil s N r).Separable := by
    rw [hfac]
    have hsepP : (∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C (a i))).Separable :=
      Polynomial.separable_prod' (fun i hi j hj hij =>
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact sub_ne_zero.mpr (ne_of_lt (nodal_mono hda hlt (Finset.mem_range.mp hj)))
          · exact sub_ne_zero.mpr (ne_of_gt (nodal_mono hda hgt (Finset.mem_range.mp hi))))))
        (fun i _ => Polynomial.separable_X_sub_C)
    set c := (pascalPencil s N r).leadingCoeff
    have hcnz : c ≠ 0 := ne_of_gt hda.2.1
    set Q := ∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C (a i))
    obtain ⟨u, v, huv⟩ := hsepP
    refine ⟨Polynomial.C c⁻¹ * u, Polynomial.C c⁻¹ * v, ?_⟩
    rw [Polynomial.derivative_C_mul]
    calc Polynomial.C c⁻¹ * u * (Polynomial.C c * Q) +
            Polynomial.C c⁻¹ * v * (Polynomial.C c * Q.derivative)
        = Polynomial.C (c⁻¹ * c) * (u * Q + v * Q.derivative) := by simp only [map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hcnz, map_one, huv, mul_one]
  have hnp : ∀ y : ℝ, (pascalPencil s N r).eval y = 0 → y ≤ 0 := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := (hda.2.2.2.2 y).mp hy
    exact hda.2.2.2.1 i hi
  refine ⟨hsp, hsep, hnp, fun hrN y hy => ?_⟩
  subst hrN
  exact lt_of_le_of_ne (hnp y hy) fun h0 =>
    ne_of_gt (pascalPencil_eval_zero_pos hs hN) (h0 ▸ hy)

private noncomputable def touchardPascal (N r : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (r + 1),
    Polynomial.C (Nat.choose r j : ℝ) *
      Polynomial.map (Int.castRingHom ℝ) (touchardPoly (N - r + j))

private theorem touchardPascal_nodal (N : ℕ) (hN : 1 ≤ N) :
    ∃ b : ℕ → ℕ → ℝ,
      (∀ r : ℕ, r ≤ N → HasNodalRoots (touchardPascal N r) N (b r)) ∧
      (∀ i j : ℕ, i < j → j ≤ N →
        (∀ k : ℕ, k < N → b i k < 0 → b j k < b i k) ∧
        (∀ k : ℕ, k + 1 < N → b i k < b j (k + 1))) := by
  have hbase : ∃ b0 b1 : ℕ → ℝ,
      HasNodalRoots (touchardPascal 1 0) 1 b0 ∧ HasNodalRoots (touchardPascal 1 1) 1 b1 ∧
      (∀ k : ℕ, k < 1 → b1 k < b0 k) ∧ (∀ k : ℕ, k + 1 < 1 → b0 k < b1 (k + 1)) := by
    have hq0 : touchardPascal 1 0 = Polynomial.X := by
      simp [touchardPascal, touchardPoly, Finset.sum_range_succ, Nat.stirlingSecond]
    have hq1 : touchardPascal 1 1 = Polynomial.X + Polynomial.C 1 := by
      simp [touchardPascal, touchardPoly, Finset.sum_range_succ, Nat.stirlingSecond, add_comm]
    refine ⟨fun _ => 0, fun _ => -1, ?_, ?_, fun _ _ => by norm_num, by simp⟩
    · rw [hq0]
      exact (nodal_of_roots _ 1 _ Polynomial.natDegree_X
        (by simp) (by simp) (by simp) (by simp)).1
    · rw [hq1]
      exact (nodal_of_roots _ 1 _ (Polynomial.natDegree_X_add_C 1)
        (by rw [Polynomial.Monic.leadingCoeff (Polynomial.monic_X_add_C 1)]; norm_num)
        (by simp) (fun _ _ => by norm_num) (fun _ _ => by simp)).1
  have hmul : ∀ M : ℕ, 1 ≤ M → touchardPascal (M + 1) 0 = Polynomial.X * touchardPascal M M := by
    intro M _
    unfold touchardPascal
    simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
      map_one, one_mul, Nat.sub_zero, add_zero, Nat.sub_self, zero_add]
    have hB := congr_arg (Polynomial.map (Int.castRingHom ℝ)) (touchardPoly_binomial_recurrence M)
    simpa [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_C] using hB
  have hstep : ∀ M r : ℕ, 1 ≤ M → r ≤ M →
      touchardPascal (M + 1) (r + 1) = touchardPascal M r + touchardPascal (M + 1) r := by
    intro M r _ hr
    set seq : ℕ → Polynomial ℝ := fun m => Polynomial.map (Int.castRingHom ℝ) (touchardPoly m)
    have hdef : ∀ K t : ℕ, touchardPascal K t =
        ∑ j ∈ Finset.range (t + 1), Polynomial.C (Nat.choose t j : ℝ) * seq (K - t + j) :=
      fun _ _ => rfl
    rw [hdef, hdef, hdef, Nat.add_sub_add_right]
    have hidx : ∀ j : ℕ, M + 1 - r + j = M - r + (j + 1) := fun j => by omega
    simp_rw [hidx]
    conv_lhs => rw [Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ _ r]
    conv_rhs => rw [Finset.sum_range_succ' _ r, Finset.sum_range_succ _ r]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, map_one, one_mul, add_zero]
    have hmid :
        (∑ j ∈ Finset.range r, Polynomial.C (Nat.choose r (j + 1) : ℝ) * seq (M - r + (j + 1))) +
          (∑ j ∈ Finset.range r, Polynomial.C (Nat.choose r j : ℝ) * seq (M - r + (j + 1))) =
        ∑ j ∈ Finset.range r,
          Polynomial.C (Nat.choose (r + 1) (j + 1) : ℝ) * seq (M - r + (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, map_add]; ring
    rw [← hmid]; abel
  have hev0 : ∀ M : ℕ, 1 ≤ M → (touchardPascal M M).eval 0 ≠ 0 := by
    intro M _
    unfold touchardPascal
    simp only [Nat.sub_self, zero_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
    rw [Finset.sum_range_succ' _ M]
    have h0 : ∑ k ∈ Finset.range M,
        (Nat.choose M (k + 1) : ℝ) *
          (Polynomial.map (Int.castRingHom ℝ) (touchardPoly (k + 1))).eval 0 = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, coeff_touchardPoly]; simp
    rw [h0, zero_add]
    simp [touchardPoly]
  obtain ⟨b, hb, _, hs⟩ := general_pascal_nodal touchardPascal 1 hbase hmul hstep hev0 N hN
  have heq : 1 + N - 1 = N := by omega
  simp only [heq] at hb hs
  exact ⟨b, hb, hs⟩

private theorem reciprocal_ordered_neg_roots (p q : Polynomial ℤ) (m : ℕ) (u : ℕ → ℝ)
    (hpq : ∀ x : ℝ, x ≠ 0 →
      Polynomial.aeval x p = x ^ m * (Polynomial.map (Int.castRingHom ℝ) q).eval x⁻¹)
    (hp0 : Polynomial.aeval (0 : ℝ) p ≠ 0)
    (hpdeg : (Polynomial.map (Int.castRingHom ℝ) p).natDegree = m)
    (hq : HasNodalRoots (Polynomial.map (Int.castRingHom ℝ) q) m u)
    (huneg : ∀ i : ℕ, i < m → u i < 0) :
    IsOrderedNegRoots p m (fun i => (u (m - 1 - i))⁻¹) := by
  set r : ℕ → ℝ := fun i => (u (m - 1 - i))⁻¹
  refine ⟨hpdeg, fun i hi => ?_, fun i hi => inv_lt_zero.mpr (huneg _ (by omega)), fun x => ?_⟩
  · have hu1 := huneg (m - 1 - (i + 1)) (by omega)
    have hu2 := huneg (m - 1 - i) (by omega)
    have hlt : u (m - 1 - (i + 1)) < u (m - 1 - i) := by
      rw [show m - 1 - i = (m - 1 - (i + 1)) + 1 by omega]
      exact hq.2.2.1 _ (by omega)
    exact (inv_lt_inv_of_neg hu2 hu1).mpr hlt
  · constructor
    · intro hx
      have hxnz : x ≠ 0 := fun h0 => hp0 (h0 ▸ hx)
      rw [hpq x hxnz, mul_eq_zero] at hx
      have hqx : (Polynomial.map (Int.castRingHom ℝ) q).eval x⁻¹ = 0 :=
        hx.resolve_left (pow_ne_zero m hxnz)
      obtain ⟨j, hj, hjx⟩ := (hq.2.2.2.2 x⁻¹).mp hqx
      refine ⟨m - 1 - j, by omega, ?_⟩
      dsimp [r]
      rw [show m - 1 - (m - 1 - j) = j by omega, ← hjx, inv_inv]
    · rintro ⟨i, hi, rfl⟩
      have hri : r i ≠ 0 := inv_ne_zero (ne_of_lt (huneg _ (by omega)))
      rw [hpq (r i) hri]
      dsimp [r]
      rw [inv_inv, (hq.2.2.2.2 _).mpr ⟨m - 1 - i, by omega, rfl⟩, mul_zero]

private theorem revRowPoly_div_X_nodal {n : ℕ} (hn : 1 ≤ n) :
    ∃ q : ℕ → ℝ,
      HasNodalRoots (pascalPencil 0 n n) (n - 1) q ∧
      (∀ i : ℕ, i < n - 1 → q i < 0) ∧
      Polynomial.map (Int.castRingHom ℝ) (revRowPoly n) = Polynomial.X * pascalPencil 0 n n := by
  obtain ⟨a, ha, _⟩ := pascalPencil_zero_nodal n hn
  have hmul := pascalPencil_mul_X 0 hn
  have hp0 : pascalPencil 0 (n + 1) 0 = Polynomial.map (Int.castRingHom ℝ) (revRowPoly n) := by
    simp [pascalPencil]
  rw [hp0] at hmul
  refine ⟨a n, ha n le_rfl, fun i hi => ?_, hmul⟩
  exact lt_of_le_of_ne ((ha n le_rfl).2.2.2.1 i hi) fun h0 =>
    ne_of_gt (pascalPencil_eval_zero_pos le_rfl hn)
      (((ha n le_rfl).2.2.2.2 0).mpr ⟨i, hi, h0.symm⟩)

private theorem rowPoly_eval_eq_rev {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    Polynomial.aeval x (rowPoly n) = x ^ (n - 1) * (pascalPencil 0 n n).eval x⁻¹ := by
  obtain ⟨_, _, _, hmul⟩ := revRowPoly_div_X_nodal hn
  have hev := congr_arg (Polynomial.eval x⁻¹) hmul
  rw [Polynomial.eval_mul, Polynomial.eval_X] at hev
  have hxn : x ^ n * (Polynomial.map (Int.castRingHom ℝ) (revRowPoly n)).eval x⁻¹ =
      Polynomial.aeval x (rowPoly n) := by
    have hlhs : x ^ n * (Polynomial.map (Int.castRingHom ℝ) (revRowPoly n)).eval x⁻¹ =
        ∑ m ∈ Finset.range (n + 1), x ^ n * ((revT n m : ℝ) * (x⁻¹) ^ m) := by
      rw [revRowPoly, Polynomial.eval_map, Polynomial.eval₂_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by simp
    have hrhs : Polynomial.aeval x (rowPoly n) =
        ∑ k ∈ Finset.range (n + 1), (T n k : ℝ) * x ^ k := by
      rw [rowPoly, map_sum]; refine Finset.sum_congr rfl fun k _ => by simp
    rw [hlhs, hrhs, ← Finset.sum_range_reflect (fun k => (T n k : ℝ) * x ^ k) (n + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := by rw [Finset.mem_range] at hm; omega
    simp only [show n + 1 - 1 - m = n - m by omega, T, show n - m ≤ n by omega, ↓reduceIte,
      show n - (n - m) = m by omega]
    have hpow : x ^ n * (x⁻¹) ^ m = x ^ (n - m) := by
      conv_lhs => rw [show n = (n - m) + m by omega]
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
    linear_combination (revT n m : ℝ) * hpow
  have hxp : x ^ n * (x⁻¹ * (pascalPencil 0 n n).eval x⁻¹) =
      x ^ (n - 1) * (pascalPencil 0 n n).eval x⁻¹ := by
    have h1 : x ^ n * x⁻¹ = x ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_add, pow_one]
      rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
    linear_combination (pascalPencil 0 n n).eval x⁻¹ * h1
  rw [← hxn, hev, hxp]

private theorem rowPoly_real_natDegree {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.map (Int.castRingHom ℝ) (rowPoly n)).natDegree = n - 1 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [Polynomial.coeff_map, coeff_rowPoly]
    rcases eq_or_lt_of_le (show n ≤ k by omega) with rfl | hgt
    · simp [T_boundary_and_pos.2.1 n hn]
    · simp [isMeijerTriangle_T.1 n k hgt]
  · rw [Polynomial.coeff_map, coeff_rowPoly, T_boundary_and_pos.2.2.1 n hn, eq_intCast]
    exact_mod_cast (show n ≠ 0 by omega)

private theorem recipStirlingPoly_real_natDegree {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.map (Int.castRingHom ℝ) (recipStirlingPoly n)).natDegree = n - 1 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [Polynomial.coeff_map, coeff_recipStirlingPoly, if_neg (by omega), map_zero]
  · rw [Polynomial.coeff_map, coeff_recipStirlingPoly, if_pos (by omega),
      show n - (n - 1) = 1 by omega]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Nat.stirlingSecond_one_right]

private theorem recipStirlingPoly_eval_eq_touchard {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    Polynomial.aeval x (recipStirlingPoly n) =
      x ^ (n - 1) * (touchardPascal (n - 1) (n - 1)).eval x⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hB : Polynomial.map (Int.castRingHom ℝ) (touchardPoly (m + 1)) =
      Polynomial.X * touchardPascal m m := by
    have := congr_arg (Polynomial.map (Int.castRingHom ℝ)) (touchardPoly_binomial_recurrence m)
    simpa [touchardPascal, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_C] using this
  have hev := congr_arg (Polynomial.eval x⁻¹) hB
  rw [Polynomial.eval_mul, Polynomial.eval_X] at hev
  have hrec : x ^ (m + 1) * (Polynomial.map (Int.castRingHom ℝ) (touchardPoly (m + 1))).eval x⁻¹ =
      Polynomial.aeval x (recipStirlingPoly (m + 1)) := by
    have hlhs :
        x ^ (m + 1) * (Polynomial.map (Int.castRingHom ℝ) (touchardPoly (m + 1))).eval x⁻¹ =
          ∑ j ∈ Finset.range (m + 1),
            x ^ (m + 1) * ((Nat.stirlingSecond (m + 1) (j + 1) : ℝ) * (x⁻¹) ^ (j + 1)) := by
      rw [touchardPoly, Polynomial.eval_map, Polynomial.eval₂_finsetSum, Finset.mul_sum,
        Finset.sum_range_succ' _ (m + 1)]
      have hz0 : x ^ (m + 1) * Polynomial.eval₂ (Int.castRingHom ℝ) x⁻¹
          (Polynomial.C (Nat.stirlingSecond (m + 1) 0 : ℤ) * Polynomial.X ^ 0) = 0 := by
        simp [Nat.stirlingSecond_succ_zero]
      rw [hz0, add_zero]
      refine Finset.sum_congr rfl fun j _ => by simp
    have hrhs : Polynomial.aeval x (recipStirlingPoly (m + 1)) =
        ∑ k ∈ Finset.range (m + 1), (Nat.stirlingSecond (m + 1) (m + 1 - k) : ℝ) * x ^ k := by
      rw [recipStirlingPoly, map_sum]; refine Finset.sum_congr rfl fun k _ => by simp
    rw [hlhs, hrhs, ← Finset.sum_range_reflect
      (fun k => (Nat.stirlingSecond (m + 1) (m + 1 - k) : ℝ) * x ^ k) (m + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m + 1 := Finset.mem_range.mp hj
    have hsub : m + 1 - (m + 1 - 1 - j) = j + 1 := by omega
    have hpow : x ^ (m + 1) * (x⁻¹) ^ (j + 1) = x ^ (m + 1 - 1 - j) := by
      conv_lhs => rw [show m + 1 = (m + 1 - 1 - j) + (j + 1) by omega]
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
    rw [hsub]; linear_combination (Nat.stirlingSecond (m + 1) (j + 1) : ℝ) * hpow
  rw [← hrec, hev, pow_succ, mul_assoc (x ^ m), ← mul_assoc x, mul_inv_cancel₀ hx, one_mul]

/-- Every row polynomial `R_n(x)` (`n ≥ 1`) of OEIS A163940 has degree `n - 1` and possesses
exactly `n - 1` simple, strictly negative real zeros `r 0 < r 1 < ... < r (n - 2) < 0`. -/
theorem rowPoly_ordered_neg_roots {n : ℕ} (hn : 1 ≤ n) :
    ∃ r : ℕ → ℝ, IsOrderedNegRoots (rowPoly n) (n - 1) r := by
  obtain ⟨u, hu, huneg, _⟩ := revRowPoly_div_X_nodal hn
  refine ⟨fun i => (u ((n - 1) - 1 - i))⁻¹,
    rowPoly_real_natDegree hn, fun i hi => ?_,
    fun i hi => inv_lt_zero.mpr (huneg _ (by omega)), fun x => ?_⟩
  · have h1 := huneg ((n - 1) - 1 - (i + 1)) (by omega)
    have h2 := huneg ((n - 1) - 1 - i) (by omega)
    refine (inv_lt_inv_of_neg h2 h1).mpr ?_
    rw [show (n - 1) - 1 - i = ((n - 1) - 1 - (i + 1)) + 1 by omega]
    exact hu.2.2.1 _ (by omega)
  · have hp0 : Polynomial.aeval (0 : ℝ) (rowPoly n) ≠ 0 := by
      have : Polynomial.aeval (0 : ℝ) (rowPoly n) = (T n 0 : ℝ) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
          ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, coeff_rowPoly, eq_intCast,
          Int.cast_natCast]
      rw [this, T_boundary_and_pos.1 n]
      norm_num
    constructor
    · intro hx
      have hxnz : x ≠ 0 := fun h0 => hp0 (h0 ▸ hx)
      rw [rowPoly_eval_eq_rev hn hxnz, mul_eq_zero] at hx
      obtain ⟨j, hj, hjx⟩ := (hu.2.2.2.2 x⁻¹).mp (hx.resolve_left (pow_ne_zero _ hxnz))
      exact ⟨(n - 1) - 1 - j, by omega, by
        dsimp only; rw [show (n - 1) - 1 - ((n - 1) - 1 - j) = j by omega, ← hjx, inv_inv]⟩
    · rintro ⟨i, hi, rfl⟩
      have hnz : (u ((n - 1) - 1 - i))⁻¹ ≠ 0 := inv_ne_zero (ne_of_lt (huneg _ (by omega)))
      rw [rowPoly_eval_eq_rev hn hnz, inv_inv,
        (hu.2.2.2.2 _).mpr ⟨(n - 1) - 1 - i, by omega, rfl⟩, mul_zero]

private theorem isOrderedNegRoots_factor {p : Polynomial ℤ} {m : ℕ} {r : ℕ → ℝ}
    (hr : IsOrderedNegRoots p m r) (hlc : 0 < (Polynomial.map (Int.castRingHom ℝ) p).leadingCoeff) :
    HasNodalRoots (Polynomial.map (Int.castRingHom ℝ) p) m r ∧
      Polynomial.map (Int.castRingHom ℝ) p =
        Polynomial.C (Polynomial.map (Int.castRingHom ℝ) p).leadingCoeff *
          ∏ i ∈ Finset.range m, (Polynomial.X - Polynomial.C (r i)) := by
  refine nodal_of_roots _ m r hr.1 hlc hr.2.1 (fun i hi => le_of_lt (hr.2.2.1 i hi)) fun i hi => ?_
  have := (hr.2.2.2 (r i)).mpr ⟨i, hi, rfl⟩
  rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at this

private theorem rowPoly_real_leadingCoeff_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (Polynomial.map (Int.castRingHom ℝ) (rowPoly n)).leadingCoeff := by
  rw [Polynomial.leadingCoeff, rowPoly_real_natDegree hn, Polynomial.coeff_map, coeff_rowPoly,
    T_boundary_and_pos.2.2.1 n hn, eq_intCast]
  exact_mod_cast (show 0 < n by omega)

/-- **Peter Bala's Conjecture (iii)** (OEIS A163940, Jul. 23, 2013): every row polynomial `R_n(x)`
(`n ≥ 0`) of OEIS A163940 has only real zeros (every complex zero has zero imaginary part). -/
theorem bala_rowPoly_only_real_zeros (n : ℕ) (z : ℂ)
    (hz : Polynomial.aeval z (rowPoly n) = 0) : z.im = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rowPoly, T, revT] at hz
  · obtain ⟨r, hr⟩ := rowPoly_ordered_neg_roots hn
    have hlc := rowPoly_real_leadingCoeff_pos hn
    have hfac := (isOrderedNegRoots_factor hr hlc).2
    have hmap : Polynomial.aeval z (rowPoly n) =
        Polynomial.eval₂ (algebraMap ℝ ℂ) z (Polynomial.map (Int.castRingHom ℝ) (rowPoly n)) := by
      rw [Polynomial.eval₂_map]
      have hc : (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = algebraMap ℤ ℂ :=
        RingHom.ext fun _ => by
        simp
      rw [hc, ← Polynomial.aeval_def]
    rw [hmap, ← Polynomial.aeval_def, hfac, map_mul, Polynomial.aeval_C, map_prod] at hz
    have hlcnz : (algebraMap ℝ ℂ) (Polynomial.map (Int.castRingHom ℝ) (rowPoly n)).leadingCoeff ≠
        0 := by
      simp [ne_of_gt hlc]
    obtain ⟨i, _, hzi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hlcnz)
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hzi
    rw [hzi]
    exact Complex.ofReal_im (r i)

/-- Every row polynomial `R_n(x)` (`n ≥ 0`) splits completely over `ℝ`, is separable (all roots
simple), and has every real root strictly negative. -/
theorem rowPoly_splits_and_simple_neg_roots (n : ℕ) :
    Polynomial.Splits (Polynomial.map (Int.castRingHom ℝ) (rowPoly n)) ∧
      (Polynomial.map (Int.castRingHom ℝ) (rowPoly n)).Separable ∧
      ∀ x : ℝ, Polynomial.aeval x (rowPoly n) = 0 → x < 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : Polynomial.map (Int.castRingHom ℝ) (rowPoly 0) = 1 := by simp [rowPoly, T, revT]
    rw [h0]
    exact ⟨Polynomial.Splits.C 1, Polynomial.separable_one, fun x hx => by
      simp [rowPoly, T, revT] at hx⟩
  · obtain ⟨r, hr⟩ := rowPoly_ordered_neg_roots hn
    have hlc := rowPoly_real_leadingCoeff_pos hn
    obtain ⟨hnod, hfac⟩ := isOrderedNegRoots_factor hr hlc
    refine ⟨?_, ?_, fun x hx => by obtain ⟨i, hi, rfl⟩ := (hr.2.2.2 x).mp hx; exact hr.2.2.1 i hi⟩
    · rw [hfac]
      exact Polynomial.Splits.mul (Polynomial.Splits.C _)
        (Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _)
    · rw [hfac]
      have hsepP : (∏ i ∈ Finset.range (n - 1), (Polynomial.X - Polynomial.C (r i))).Separable :=
        Polynomial.separable_prod' (fun i hi j hj hij =>
          Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (by
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact sub_ne_zero.mpr (ne_of_lt (nodal_mono hnod hlt (Finset.mem_range.mp hj)))
            · exact sub_ne_zero.mpr (ne_of_gt (nodal_mono hnod hgt (Finset.mem_range.mp hi))))))
          (fun _ _ => Polynomial.separable_X_sub_C)
      set c := (Polynomial.map (Int.castRingHom ℝ) (rowPoly n)).leadingCoeff
      have hcnz : c ≠ 0 := ne_of_gt hlc
      set Q := ∏ i ∈ Finset.range (n - 1), (Polynomial.X - Polynomial.C (r i))
      obtain ⟨u, v, huv⟩ := hsepP
      refine ⟨Polynomial.C c⁻¹ * u, Polynomial.C c⁻¹ * v, ?_⟩
      rw [Polynomial.derivative_C_mul]
      calc Polynomial.C c⁻¹ * u * (Polynomial.C c * Q) +
              Polynomial.C c⁻¹ * v * (Polynomial.C c * Q.derivative)
          = Polynomial.C (c⁻¹ * c) * (u * Q + v * Q.derivative) := by simp only [map_mul]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hcnz, map_one, huv, mul_one]

/-- Strict interlacing of consecutive OEIS A163940 row polynomials: for every `n ≥ 2`, the `n - 1`
roots of `R_n(x)` strictly interlace the `n` roots of `R_{n + 1}(x)`. -/
theorem rowPoly_consecutive_strict_interlacing {n : ℕ} (hn : 2 ≤ n) {r r' : ℕ → ℝ}
    (hr : IsOrderedNegRoots (rowPoly n) (n - 1) r)
    (hr' : IsOrderedNegRoots (rowPoly (n + 1)) n r') :
    ∀ i : ℕ, i < n - 1 → r' i < r i ∧ r i < r' (i + 1) := by
  obtain ⟨a, ha, _⟩ := pascalPencil_zero_nodal n (by omega)
  obtain ⟨b, hb, hbs⟩ := pascalPencil_zero_nodal (n + 1) (by omega)
  have hneg_a : ∀ k : ℕ, k < n - 1 → a n k < 0 := fun k hk =>
    lt_of_le_of_ne ((ha n le_rfl).2.2.2.1 k hk) fun h0 =>
      ne_of_gt (pascalPencil_eval_zero_pos le_rfl (by omega))
        (((ha n le_rfl).2.2.2.2 0).mpr ⟨k, hk, h0.symm⟩)
  have hneg_b : ∀ k : ℕ, k < n → b (n + 1) k < 0 := fun k hk =>
    lt_of_le_of_ne ((hb (n + 1) le_rfl).2.2.2.1 k hk) fun h0 =>
      ne_of_gt (pascalPencil_eval_zero_pos le_rfl (by omega))
        (((hb (n + 1) le_rfl).2.2.2.2 0).mpr ⟨k, hk, h0.symm⟩)
  have hb0_eq : ∀ k : ℕ, k < n - 1 → b 0 k = a n k := fun k hk => by
    have hmul0 : HasNodalRoots (pascalPencil 0 (n + 1) 0) (n + 1 - 1)
        (fun i => if i < n - 1 then a n i else 0) := by
      rw [pascalPencil_mul_X 0 (by omega), show n + 1 - 1 = n - 1 + 1 by omega]
      exact nodal_mul_X (ha n le_rfl) hneg_a
    have h1 := nodal_unique (hb 0 (by omega)) hmul0 k (by omega)
    rwa [if_pos hk] at h1
  have hy_ilace : ∀ k : ℕ, k < n - 1 → b (n + 1) k < a n k ∧ a n k < b (n + 1) (k + 1) := by
    intro k hk
    have h0 := hbs 0 (n + 1) (by omega) le_rfl
    simp only [Nat.add_sub_cancel] at h0
    rw [← hb0_eq k hk]
    exact ⟨h0.1 k (by omega) (by rw [hb0_eq k hk]; exact hneg_a k hk), h0.2 k (by omega)⟩
  have hreq : ∀ i : ℕ, i < n - 1 → r i = (a n (n - 2 - i))⁻¹ := by
    intro i hi
    have hnod1 := (isOrderedNegRoots_factor hr (rowPoly_real_leadingCoeff_pos (by omega))).1
    have hcan : IsOrderedNegRoots (rowPoly n) (n - 1) (fun j => (a n (n - 2 - j))⁻¹) := by
      refine ⟨rowPoly_real_natDegree (by omega), fun j hj => ?_,
        fun j hj => inv_lt_zero.mpr (hneg_a _ (by omega)), fun x => ?_⟩
      · refine (inv_lt_inv_of_neg (hneg_a _ (by omega)) (hneg_a _ (by omega))).mpr ?_
        rw [show n - 2 - j = (n - 2 - (j + 1)) + 1 by omega]
        exact (ha n le_rfl).2.2.1 _ (by omega)
      · constructor
        · intro hx
          have hxnz : x ≠ 0 := fun h0 => by
            obtain ⟨l, hl, hxl⟩ := (hr.2.2.2 x).mp hx
            linarith [hr.2.2.1 l hl]
          rw [rowPoly_eval_eq_rev (by omega) hxnz, mul_eq_zero] at hx
          obtain ⟨l, hl, hxl⟩ :=
            ((ha n le_rfl).2.2.2.2 x⁻¹).mp (hx.resolve_left (pow_ne_zero _ hxnz))
          exact ⟨n - 2 - l, by omega, by
            dsimp only; rw [show n - 2 - (n - 2 - l) = l by omega, ← hxl, inv_inv]⟩
        · rintro ⟨l, hl, rfl⟩
          have hnz : (a n (n - 2 - l))⁻¹ ≠ 0 := inv_ne_zero (ne_of_lt (hneg_a _ (by omega)))
          rw [rowPoly_eval_eq_rev (by omega) hnz, inv_inv,
            ((ha n le_rfl).2.2.2.2 _).mpr ⟨n - 2 - l, by omega, rfl⟩, mul_zero]
    exact nodal_unique hnod1
      (isOrderedNegRoots_factor hcan (rowPoly_real_leadingCoeff_pos (by omega))).1 i hi
  have hr'eq : ∀ i : ℕ, i < n → r' i = (b (n + 1) (n - 1 - i))⁻¹ := by
    intro i hi
    have hnod1 := (isOrderedNegRoots_factor hr' (rowPoly_real_leadingCoeff_pos (by omega))).1
    have hbn := hb (n + 1) le_rfl
    simp only [Nat.add_sub_cancel] at hbn
    have hcan : IsOrderedNegRoots (rowPoly (n + 1)) n (fun j => (b (n + 1) (n - 1 - j))⁻¹) := by
      refine ⟨rowPoly_real_natDegree (by omega), fun j hj => ?_,
        fun j hj => inv_lt_zero.mpr (hneg_b _ (by omega)), fun x => ?_⟩
      · refine (inv_lt_inv_of_neg (hneg_b _ (by omega)) (hneg_b _ (by omega))).mpr ?_
        rw [show n - 1 - j = (n - 1 - (j + 1)) + 1 by omega]
        exact hbn.2.2.1 _ (by omega)
      · constructor
        · intro hx
          have hxnz : x ≠ 0 := fun h0 => by
            obtain ⟨l, hl, hxl⟩ := (hr'.2.2.2 x).mp hx
            linarith [hr'.2.2.1 l hl]
          rw [rowPoly_eval_eq_rev (n := n + 1) (by omega) hxnz, mul_eq_zero] at hx
          obtain ⟨l, hl, hxl⟩ :=
            (hbn.2.2.2.2 x⁻¹).mp (hx.resolve_left (pow_ne_zero _ hxnz))
          exact ⟨n - 1 - l, by omega, by
            dsimp only; rw [show n - 1 - (n - 1 - l) = l by omega, ← hxl, inv_inv]⟩
        · rintro ⟨l, hl, rfl⟩
          have hnz : (b (n + 1) (n - 1 - l))⁻¹ ≠ 0 :=
            inv_ne_zero (ne_of_lt (hneg_b _ (by omega)))
          rw [rowPoly_eval_eq_rev (n := n + 1) (by omega) hnz, inv_inv,
            (hbn.2.2.2.2 _).mpr ⟨n - 1 - l, by omega, rfl⟩, mul_zero]
    exact nodal_unique hnod1
      (isOrderedNegRoots_factor hcan (rowPoly_real_leadingCoeff_pos (by omega))).1 i hi
  intro i hi
  rw [hreq i hi, hr'eq i (by omega), hr'eq (i + 1) (by omega)]
  set k := n - 2 - i
  have hk : k < n - 1 := by omega
  obtain ⟨h1, h2⟩ := hy_ilace k hk
  rw [show n - 1 - i = k + 1 by omega, show n - 1 - (i + 1) = k by omega]
  exact ⟨(inv_lt_inv_of_neg (hneg_b (k + 1) (by omega)) (hneg_a k hk)).mpr h2,
    (inv_lt_inv_of_neg (hneg_a k hk) (hneg_b k (by omega))).mpr h1⟩

/-- Every reciprocal Touchard-Stirling polynomial `B*_n(x) = recipStirlingPoly n` (`n ≥ 1`) has
degree `n - 1` and `n - 1` simple strictly negative real zeros (Harper 1967). -/
theorem recipStirlingPoly_ordered_neg_roots {n : ℕ} (hn : 1 ≤ n) :
    ∃ b : ℕ → ℝ, IsOrderedNegRoots (recipStirlingPoly n) (n - 1) b := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · refine ⟨fun _ => 0, recipStirlingPoly_real_natDegree le_rfl, by simp, by simp, fun x => ?_⟩
    simp [recipStirlingPoly, Nat.stirlingSecond]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    obtain ⟨v, hv, _⟩ := touchardPascal_nodal m hm
    have hvneg : ∀ k : ℕ, k < m → v m k < 0 := fun k hk =>
      lt_of_le_of_ne ((hv m le_rfl).2.2.2.1 k hk) fun h0 => by
        have hz := ((hv m le_rfl).2.2.2.2 0).mpr ⟨k, hk, h0.symm⟩
        unfold touchardPascal at hz
        simp only [Nat.sub_self, zero_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C] at hz
        rw [Finset.sum_range_succ' _ m] at hz
        have htail : ∑ j ∈ Finset.range m,
            (Nat.choose m (j + 1) : ℝ) *
              (Polynomial.map (Int.castRingHom ℝ) (touchardPoly (j + 1))).eval 0 = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, coeff_touchardPoly]
            simp
        rw [htail, zero_add] at hz
        simp [touchardPoly] at hz
    simp only [Nat.add_sub_cancel]
    refine ⟨fun i => (v m (m - 1 - i))⁻¹,
      by simpa using recipStirlingPoly_real_natDegree (show 1 ≤ m + 1 by omega),
      fun i hi => ?_, fun i hi => inv_lt_zero.mpr (hvneg _ (by omega)), fun x => ?_⟩
    · refine (inv_lt_inv_of_neg (hvneg _ (by omega)) (hvneg _ (by omega))).mpr ?_
      rw [show m - 1 - i = (m - 1 - (i + 1)) + 1 by omega]
      exact (hv m le_rfl).2.2.1 _ (by omega)
    · have hp0 : Polynomial.aeval (0 : ℝ) (recipStirlingPoly (m + 1)) ≠ 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
          ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, coeff_recipStirlingPoly,
          if_pos (by omega), Nat.sub_zero, Nat.stirlingSecond_self]
        simp
      constructor
      · intro hx
        have hxnz : x ≠ 0 := fun h0 => hp0 (h0 ▸ hx)
        rw [recipStirlingPoly_eval_eq_touchard (show 1 ≤ m + 1 by omega) hxnz,
          Nat.add_sub_cancel, mul_eq_zero] at hx
        obtain ⟨j, hj, hjx⟩ :=
          ((hv m le_rfl).2.2.2.2 x⁻¹).mp (hx.resolve_left (pow_ne_zero m hxnz))
        exact ⟨m - 1 - j, by omega, by
          dsimp only; rw [show m - 1 - (m - 1 - j) = j by omega, ← hjx, inv_inv]⟩
      · rintro ⟨i, hi, rfl⟩
        have hnz : (v m (m - 1 - i))⁻¹ ≠ 0 := inv_ne_zero (ne_of_lt (hvneg _ (by omega)))
        rw [recipStirlingPoly_eval_eq_touchard (show 1 ≤ m + 1 by omega) hnz,
          Nat.add_sub_cancel, inv_inv,
          ((hv m le_rfl).2.2.2.2 _).mpr ⟨m - 1 - i, by omega, rfl⟩, mul_zero]

private theorem pencil_lower_root_bound {u v : Polynomial ℝ} {m : ℕ} {q b : ℕ → ℝ}
    (hu : HasNodalRoots u m q) (hv : HasNodalRoots v (m + 1) b)
    (hpencil : ∀ s : ℝ, 0 < s → ∃ z : ℕ → ℝ,
      HasNodalRoots (u + Polynomial.C s * v) (m + 1) z) :
    ∀ k : ℕ, k < m → b k < q k := by
  by_contra hnot
  have hex : ∃ k : ℕ, k < m ∧ q k ≤ b k := by
    by_contra hall
    exact hnot fun k hk => lt_of_not_ge fun hle => hall ⟨k, hk, hle⟩
  have hmax : ∃ k : ℕ, k < m ∧ q k ≤ b k ∧ ∀ j : ℕ, k < j → j < m → b j < q j := by
    let S := (Finset.range m).filter (fun k => q k ≤ b k)
    obtain ⟨k0, hk0, hle0⟩ := hex
    have hSne : S.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk0, hle0⟩⟩
    refine ⟨S.max' hSne, ?_, ?_, ?_⟩
    · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S hSne)).1
    · exact (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    · intro j hkj hjm
      by_contra hnj
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, le_of_not_gt hnj⟩
      exact absurd (Finset.le_max' S j hjS) (by omega)
  obtain ⟨k, hkm, hqkbk, hgt⟩ := hmax
  have hderiv_sign : ∀ (p : Polynomial ℝ) (d : ℕ) (r : ℕ → ℝ),
      HasNodalRoots p d r → ∀ j : ℕ, j < d →
        0 < (-1 : ℝ) ^ (d - 1 - j) * p.derivative.eval (r j) := by
    intro p d r hp j hj
    have hfac := nodal_factor hp
    have hsplit : ∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C (r i)) =
        (Polynomial.X - Polynomial.C (r j)) *
          ∏ i ∈ (Finset.range d).erase j, (Polynomial.X - Polynomial.C (r i)) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj)).symm
    rw [hsplit, ← mul_assoc, mul_comm (Polynomial.C _), mul_assoc] at hfac
    set Q := Polynomial.C p.leadingCoeff *
      ∏ i ∈ (Finset.range d).erase j, (Polynomial.X - Polynomial.C (r i))
    have hder : p.derivative.eval (r j) = Q.eval (r j) := by
      simp [hfac, Polynomial.derivative_mul]
    rw [hder]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ _) p.leadingCoeff, mul_assoc]
    refine mul_pos hp.2.1 ?_
    have herase : (Finset.range d).erase j = Finset.range j ∪ Finset.Ico (j + 1) d := by
      ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range j) (Finset.Ico (j + 1) d) := by
      refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [herase, Finset.prod_union hdisj, mul_comm ((-1 : ℝ) ^ _), mul_assoc]
    refine mul_pos (Finset.prod_pos fun i hi =>
      sub_pos.mpr (nodal_mono hp (Finset.mem_range.mp hi) hj)) ?_
    have hcard : (-1 : ℝ) ^ (d - 1 - j) = ∏ _i ∈ Finset.Ico (j + 1) d, (-1 : ℝ) := by
      rw [Finset.prod_const, Nat.card_Ico]; congr 1; omega
    rw [hcard, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    linarith [nodal_mono hp (show j < i by omega) hi.2]
  rcases eq_or_lt_of_le hqkbk with heq | hlt
  · have hdu := hderiv_sign u m q hu k hkm
    have hdv := hderiv_sign v (m + 1) b hv k (by omega)
    rw [heq] at hdu
    simp only [Nat.add_sub_cancel] at hdv
    have hdu' : 0 < (-1 : ℝ) ^ (m - 1 - k) * u.derivative.eval (b k) := hdu
    have hdv' : (-1 : ℝ) ^ (m - 1 - k) * v.derivative.eval (b k) < 0 := by
      rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ] at hdv
      linarith
    have hvnz : v.derivative.eval (b k) ≠ 0 := fun h => by rw [h, mul_zero] at hdv'; linarith
    set s0 := -u.derivative.eval (b k) / v.derivative.eval (b k)
    have hs0 : 0 < s0 := by
      have hprod : u.derivative.eval (b k) * v.derivative.eval (b k) < 0 := by
        have := mul_neg_of_pos_of_neg hdu' hdv'
        have hsq : (-1 : ℝ) ^ (m - 1 - k) * (-1 : ℝ) ^ (m - 1 - k) = 1 := by
          rw [← pow_add, ← two_mul, even_two_mul _ |>.neg_one_pow]
        have heq2 : ((-1 : ℝ) ^ (m - 1 - k) * u.derivative.eval (b k)) *
            ((-1 : ℝ) ^ (m - 1 - k) * v.derivative.eval (b k)) =
            u.derivative.eval (b k) * v.derivative.eval (b k) := by
          calc _ = ((-1 : ℝ) ^ (m - 1 - k) * (-1 : ℝ) ^ (m - 1 - k)) *
              (u.derivative.eval (b k) * v.derivative.eval (b k)) := by ring
            _ = _ := by rw [hsq, one_mul]
        rwa [heq2] at this
      rcases lt_or_gt_of_ne hvnz with hvn | hvp
      · have hup : 0 < u.derivative.eval (b k) := by nlinarith
        exact div_pos_of_neg_of_neg (by linarith) hvn
      · have hun : u.derivative.eval (b k) < 0 := by nlinarith
        exact div_pos (by linarith) hvp
    obtain ⟨z, hz⟩ := hpencil s0 hs0
    have hpz0 : (u + Polynomial.C s0 * v).eval (b k) = 0 := by
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        ← heq, (hu.2.2.2.2 _).mpr ⟨k, hkm, rfl⟩, heq,
        (hv.2.2.2.2 _).mpr ⟨k, by omega, rfl⟩, mul_zero, add_zero]
    obtain ⟨j, hj, hzj⟩ := (hz.2.2.2.2 (b k)).mp hpz0
    have hdz := hderiv_sign _ (m + 1) z hz j hj
    have hdz0 : (u + Polynomial.C s0 * v).derivative.eval (b k) = 0 := by
      rw [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C]
      dsimp [s0]
      field_simp [hvnz]
      ring
    rw [← hzj, hdz0, mul_zero] at hdz
    linarith
  · have hubk : u.eval (b k) ≠ 0 := fun h0 => by
      obtain ⟨j, hj, hqj⟩ := (hu.2.2.2.2 (b k)).mp h0
      rcases lt_or_gt_of_ne (show j ≠ k by intro h; subst h; linarith) with hjk | hkj
      · linarith [nodal_mono hu hjk hkm]
      · have := hgt j hkj hj
        have := nodal_mono hv hkj (by omega)
        linarith
    have hps_bk : ∀ s : ℝ, (u + Polynomial.C s * v).eval (b k) ≠ 0 := fun s => by
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        (hv.2.2.2.2 (b k)).mpr ⟨k, by omega, rfl⟩, mul_zero, add_zero]
      exact hubk
    let A : Set ℝ := {s : ℝ | 0 < s ∧ ∃ z : ℕ → ℝ,
      HasNodalRoots (u + Polynomial.C s * v) (m + 1) z ∧ z (k + 1) < b k}
    let B : Set ℝ := {s : ℝ | 0 < s ∧ ∃ z : ℕ → ℝ,
      HasNodalRoots (u + Polynomial.C s * v) (m + 1) z ∧ b k < z (k + 1)}
    have hcount_lt : ∀ (s : ℝ) (z : ℕ → ℝ) (r : ℕ) (t : ℕ → ℝ),
        HasNodalRoots (u + Polynomial.C s * v) (m + 1) z →
        1 ≤ r → r ≤ m + 1 →
        (∀ i : ℕ, i < r → t i < t (i + 1)) →
        (∀ i : ℕ, i ≤ r →
          0 < (-1 : ℝ) ^ (m + 1 - i) * (u + Polynomial.C s * v).eval (t i)) →
        z (r - 1) < t r := by
      intro s z r t hz hr hrm ht hsg
      have hroot : ∀ i : ℕ, ∃ y : ℝ, i < r → t i < y ∧ y < t (i + 1) ∧
          (u + Polynomial.C s * v).eval y = 0 := by
        intro i; by_cases hi : i < r
        swap; · exact ⟨0, fun h => absurd h hi⟩
        suffices ∃ y : ℝ, t i < y ∧ y < t (i + 1) ∧ (u + Polynomial.C s * v).eval y = 0 from
          let ⟨y, hy⟩ := this; ⟨y, fun _ => hy⟩
        have ha := hsg i (by omega)
        have hb := hsg (i + 1) (by omega)
        have hb' : (-1 : ℝ) ^ (m + 1 - i) * (u + Polynomial.C s * v).eval (t (i + 1)) < 0 := by
          rw [show m + 1 - i = (m + 1 - (i + 1)) + 1 by omega, pow_succ] at ha ⊢
          linarith
        exact exists_root_between (ht i hi) _ ha hb'
      choose y hy using hroot
      have hidx : ∀ i : ℕ, i < r → z i ≤ y i := by
        intro i hi
        induction i with
        | zero =>
          obtain ⟨j, hj, hzj⟩ := (hz.2.2.2.2 (y 0)).mp (hy 0 hi).2.2
          rw [hzj]
          rcases Nat.eq_zero_or_pos j with rfl | hpos
          · exact le_rfl
          · exact le_of_lt (nodal_mono hz hpos hj)
        | succ i ih =>
          have hlt' : z i < y (i + 1) :=
            lt_of_le_of_lt (ih (by omega))
              (lt_trans (hy i (by omega)).2.1 (hy (i + 1) hi).1)
          obtain ⟨j, hj, hzj⟩ := (hz.2.2.2.2 (y (i + 1))).mp (hy (i + 1) hi).2.2
          rw [hzj]
          have hij : i + 1 ≤ j := by
            by_contra h
            have : z j ≤ z i :=
              if hji : j = i then hji ▸ le_rfl else le_of_lt (nodal_mono hz (by omega) (by omega))
            linarith
          exact if hji : i + 1 = j then hji ▸ le_rfl else le_of_lt (nodal_mono hz (by omega) hj)
      have hlast : y (r - 1) < t r := by
        have := (hy (r - 1) (by omega)).2.1
        rwa [show r - 1 + 1 = r by omega] at this
      exact lt_of_le_of_lt (hidx (r - 1) (by omega)) hlast
    have hcount_gt : ∀ (s : ℝ) (z : ℕ → ℝ) (t : ℕ → ℝ),
        HasNodalRoots (u + Polynomial.C s * v) (m + 1) z →
        (∀ i : ℕ, i < m - k → t i < t (i + 1)) →
        b k ≤ t 0 →
        (∀ i : ℕ, i ≤ m - k →
          0 < (-1 : ℝ) ^ (m - k - i) * (u + Polynomial.C s * v).eval (t i)) →
        b k < z (k + 1) := by
      intro s z t hz ht hbt hsg
      have hroot : ∀ i : ℕ, ∃ y : ℝ, i < m - k → t i < y ∧ y < t (i + 1) ∧
          (u + Polynomial.C s * v).eval y = 0 := by
        intro i; by_cases hi : i < m - k
        swap; · exact ⟨0, fun h => absurd h hi⟩
        suffices ∃ y : ℝ, t i < y ∧ y < t (i + 1) ∧ (u + Polynomial.C s * v).eval y = 0 from
          let ⟨y, hy⟩ := this; ⟨y, fun _ => hy⟩
        have ha := hsg i (by omega)
        have hb := hsg (i + 1) (by omega)
        have hb' : (-1 : ℝ) ^ (m - k - i) * (u + Polynomial.C s * v).eval (t (i + 1)) < 0 := by
          rw [show m - k - i = (m - k - (i + 1)) + 1 by omega, pow_succ]
          linarith
        exact exists_root_between (ht i hi) _ ha hb'
      choose y hy using hroot
      have hidx : ∀ l : ℕ, l < m - k → y (m - k - 1 - l) ≤ z (m - l) := by
        intro l hl
        induction l with
        | zero =>
          simp only [Nat.sub_zero]
          obtain ⟨j, hj, hzj⟩ :=
            (hz.2.2.2.2 (y (m - k - 1))).mp (hy (m - k - 1) (by omega)).2.2
          rw [hzj]
          exact if hjm : j = m then hjm ▸ le_rfl else le_of_lt (nodal_mono hz (by omega) (by omega))
        | succ l ih =>
          have hprev : y (m - k - 1 - (l + 1)) < z (m - l) :=
            lt_of_lt_of_le
              (lt_trans (hy (m - k - 1 - (l + 1)) (by omega)).2.1
                (by rw [show m - k - 1 - (l + 1) + 1 = m - k - 1 - l by omega]
                    exact (hy (m - k - 1 - l) (by omega)).1))
              (ih (by omega))
          obtain ⟨j, hj, hzj⟩ :=
            (hz.2.2.2.2 (y (m - k - 1 - (l + 1)))).mp (hy _ (by omega)).2.2
          rw [hzj]
          have hjl : j ≤ m - (l + 1) := by
            by_contra h
            have : z (m - l) ≤ z j :=
              if h' : m - l = j then h' ▸ le_rfl else le_of_lt (nodal_mono hz (by omega) hj)
            linarith
          exact if h' : j = m - (l + 1) then h' ▸ le_rfl
            else le_of_lt (nodal_mono hz (by omega) (by omega))
      have h0 := hidx (m - k - 1) (by omega)
      rw [Nat.sub_self, show m - (m - k - 1) = k + 1 by omega] at h0
      exact lt_of_le_of_lt hbt (lt_of_lt_of_le (hy 0 (by omega)).1 h0)
    have hopen_fin : ∀ (s0 : ℝ) (npts : ℕ) (t : ℕ → ℝ) (e : ℕ → ℕ),
        0 < s0 →
        (∀ i : ℕ, i ≤ npts →
          0 < (-1 : ℝ) ^ (e i) * (u + Polynomial.C s0 * v).eval (t i)) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s - s0| < δ → 0 < s ∧
          ∀ i : ℕ, i ≤ npts →
            0 < (-1 : ℝ) ^ (e i) * (u + Polynomial.C s * v).eval (t i) := by
      intro s0 npts t e hs0 hpos
      have hsingle : ∀ i : ℕ, i ≤ npts → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s - s0| < δ →
          0 < (-1 : ℝ) ^ (e i) * (u + Polynomial.C s * v).eval (t i) := by
        intro i hi
        set val0 := (-1 : ℝ) ^ (e i) * (u + Polynomial.C s0 * v).eval (t i)
        have hv0 : 0 < val0 := hpos i hi
        set M := |v.eval (t i)| + 1
        have hMp : 0 < M := by positivity
        refine ⟨val0 / (2 * M), by positivity, fun s hs => ?_⟩
        have hdiff : (-1 : ℝ) ^ (e i) * (u + Polynomial.C s * v).eval (t i) - val0 =
            (-1 : ℝ) ^ (e i) * (s - s0) * v.eval (t i) := by
          dsimp [val0]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
          ring
        have habs : |(-1 : ℝ) ^ (e i) * (s - s0) * v.eval (t i)| < val0 / 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          calc
            |s - s0| * |v.eval (t i)| ≤ |s - s0| * M :=
              mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (abs_nonneg _)
            _ < (val0 / (2 * M)) * M := mul_lt_mul_of_pos_right hs hMp
            _ = val0 / 2 := by field_simp [ne_of_gt hMp]
        have := neg_abs_le ((-1 : ℝ) ^ (e i) * (s - s0) * v.eval (t i))
        linarith
      choose d hd using hsingle
      let df : ℕ → ℝ := fun i => if hi : i ≤ npts then d i hi else 1
      let D : ℝ := (Finset.range (npts + 1)).inf' ⟨0, by simp⟩ df
      have hDp : 0 < D := by
        refine (Finset.lt_inf'_iff _).mpr ?_
        intro i hi
        rw [Finset.mem_range] at hi
        simp only [df, dif_pos (show i ≤ npts by omega)]
        exact (hd i (by omega)).1
      refine ⟨min (s0 / 2) D, lt_min (by linarith) hDp, fun s hs => ?_⟩
      have hs1 : |s - s0| < s0 / 2 := lt_of_lt_of_le hs (min_le_left _ _)
      have hs2 : |s - s0| < D := lt_of_lt_of_le hs (min_le_right _ _)
      refine ⟨by linarith [(abs_lt.mp hs1).1], fun i hi => ?_⟩
      have hdi : D ≤ d i hi := by
        have hle : D ≤ df i := Finset.inf'_le df (Finset.mem_range.mpr (by omega))
        simpa only [df, dif_pos hi] using hle
      exact (hd i hi).2 s (lt_of_lt_of_le hs2 hdi)
    have hAopen : IsOpen A := by
      rw [Metric.isOpen_iff]
      rintro s0 ⟨hs0, z, hz, hzk⟩
      have hbk_z : ∀ j : ℕ, k + 2 ≤ j → j < m + 1 →
          (z (k + 1) + min (b k) (z (k + 2))) / 2 < z j := by
        intro j hkj hjm
        have h1 : z (k + 1) < min (b k) (z (k + 2)) :=
          lt_min hzk (hz.2.2.1 (k + 1) (by omega))
        have h2 : min (b k) (z (k + 2)) ≤ z (k + 2) := min_le_right _ _
        have h3 : z (k + 2) ≤ z j :=
          if h' : k + 2 = j then h' ▸ le_rfl else le_of_lt (nodal_mono hz (by omega) hjm)
        linarith
      set t2 : ℕ → ℝ := fun i =>
        if i = 0 then z 0 - 1
        else if i ≤ k + 1 then (z (i - 1) + z i) / 2
        else (z (k + 1) + min (b k) (if k + 2 < m + 1 then z (k + 2) else b k)) / 2
      have ht2 : ∀ i : ℕ, i < k + 2 → t2 i < t2 (i + 1) := by
        intro i hi
        dsimp [t2]
        rcases i with _ | i
        · simp only [↓reduceIte, show 1 ≤ k + 1 by omega]
          linarith [hz.2.2.1 0 (by omega)]
        · have hle1 : i + 1 ≤ k + 1 := by omega
          simp only [Nat.add_one_ne_zero, hle1, ↓reduceIte, Nat.add_sub_cancel]
          by_cases h1 : i + 1 + 1 ≤ k + 1
          · rw [if_pos h1]
            linarith [hz.2.2.1 i (by omega), hz.2.2.1 (i + 1) (by omega)]
          · rw [if_neg h1]
            have hik : i = k := by omega
            subst hik
            by_cases h2 : i + 2 < m + 1
            · rw [if_pos h2]
              linarith [lt_min hzk (hz.2.2.1 (i + 1) h2), hz.2.2.1 i (by omega)]
            · rw [if_neg h2, min_self]
              linarith [hz.2.2.1 i (by omega)]
      have hsg2 : ∀ i : ℕ, i ≤ k + 2 →
          0 < (-1 : ℝ) ^ (m + 1 - i) * (u + Polynomial.C s0 * v).eval (t2 i) := by
        intro i hi
        refine nodal_sign hz i (by omega) (t2 i) (fun j hj => ?_) (fun j hji hjm => ?_)
        · dsimp [t2]
          rcases i with _ | i
          · omega
          · rw [if_neg (by omega)]
            by_cases h1 : i + 1 ≤ k + 1
            · rw [if_pos h1, Nat.add_sub_cancel]
              have hle : z j ≤ z i :=
                if h' : j = i then h' ▸ le_rfl else le_of_lt (nodal_mono hz (by omega) (by omega))
              linarith [hz.2.2.1 i (by omega)]
            · rw [if_neg h1]
              have hik : i = k + 1 := by omega
              subst hik
              have hle : z j ≤ z (k + 1) :=
                if h' : j = k + 1 then h' ▸ le_rfl
                else le_of_lt (nodal_mono hz (by omega) (by omega))
              by_cases h2 : k + 2 < m + 1
              · rw [if_pos h2]; linarith [lt_min hzk (hz.2.2.1 (k + 1) h2)]
              · rw [if_neg h2, min_self]; linarith
        · dsimp [t2]
          rcases i with _ | i
          · simp only [↓reduceIte]
            have hle : z 0 ≤ z j :=
              if h' : 0 = j then h' ▸ le_rfl else le_of_lt (nodal_mono hz (by omega) hjm)
            linarith
          · rw [if_neg (by omega)]
            by_cases h1 : i + 1 ≤ k + 1
            · rw [if_pos h1, Nat.add_sub_cancel]
              have hle : z (i + 1) ≤ z j :=
                if h' : i + 1 = j then h' ▸ le_rfl else le_of_lt (nodal_mono hz (by omega) hjm)
              linarith [hz.2.2.1 i (by omega)]
            · rw [if_neg h1, if_pos (show k + 2 < m + 1 by omega)]
              exact hbk_z j (by omega) hjm
      have ht2top : t2 (k + 2) < b k := by
        have hne : k + 2 ≠ 0 := by omega
        have hnle : ¬ (k + 2 ≤ k + 1) := by omega
        simp only [t2, hne, hnle, ↓reduceIte]
        linarith [min_le_left (b k) (if k + 2 < m + 1 then z (k + 2) else b k)]
      obtain ⟨δ, hδ, hall⟩ := hopen_fin s0 (k + 2) t2 (fun i => m + 1 - i) hs0 hsg2
      refine ⟨δ, hδ, fun s hs => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hs
      obtain ⟨hsp, hspos⟩ := hall s hs
      obtain ⟨zs, hzs⟩ := hpencil s hsp
      refine ⟨hsp, zs, hzs, lt_trans
        (hcount_lt s zs (k + 2) t2 hzs (by omega) (by omega) ht2 hspos) ht2top⟩
    have hBopen : IsOpen B := by
      rw [Metric.isOpen_iff]
      rintro s0 ⟨hs0, z, hz, hzk⟩
      set t2 : ℕ → ℝ := fun i =>
        if i = 0 then (max (b k) (z k) + z (k + 1)) / 2
        else if i < m - k then (z (k + i) + z (k + i + 1)) / 2
        else z m + 1
      have hmaxlt : max (b k) (z k) < z (k + 1) := max_lt hzk (hz.2.2.1 k (by omega))
      have ht2 : ∀ i : ℕ, i < m - k → t2 i < t2 (i + 1) := by
        intro i hi
        dsimp [t2]
        rcases i with _ | i
        · simp only [↓reduceIte]
          split_ifs with h
          · linarith [hz.2.2.1 (k + 1) (by omega)]
          · have hkm1 : k + 1 = m := by omega
            rw [← hkm1]; linarith
        · have hlt1 : i + 1 < m - k := by omega
          simp only [Nat.add_one_ne_zero, hlt1, ↓reduceIte]
          split_ifs with h
          · rw [show k + (i + 1 + 1) = k + (i + 1) + 1 by omega]
            linarith [hz.2.2.1 (k + (i + 1)) (by omega), hz.2.2.1 (k + (i + 1) + 1) (by omega)]
          · have hkm1 : k + (i + 1) + 1 = m := by omega
            rw [← hkm1]; linarith [hz.2.2.1 (k + (i + 1)) (by omega)]
      have hsg2 : ∀ i : ℕ, i ≤ m - k →
          0 < (-1 : ℝ) ^ (m - k - i) * (u + Polynomial.C s0 * v).eval (t2 i) := by
        intro i hi
        have hexp : m - k - i = m + 1 - (k + 1 + i) := by omega
        rw [hexp]
        refine nodal_sign hz (k + 1 + i) (by omega) (t2 i) (fun j hj => ?_) (fun j hji hjm => ?_)
        · dsimp [t2]
          rcases i with _ | i
          · simp only [↓reduceIte]
            have hle : z j ≤ z k :=
              if h' : j = k then h' ▸ le_rfl else le_of_lt (nodal_mono hz (by omega) (by omega))
            have : z k ≤ max (b k) (z k) := le_max_right _ _
            linarith
          · rw [if_neg (by omega)]
            split_ifs with h
            · have hle : z j ≤ z (k + (i + 1)) :=
                if h' : j = k + (i + 1) then h' ▸ le_rfl
                else le_of_lt (nodal_mono hz (by omega) (by omega))
              linarith [hz.2.2.1 (k + (i + 1)) (by omega)]
            · have hle : z j ≤ z m :=
                if h' : j = m then h' ▸ le_rfl else le_of_lt (nodal_mono hz (by omega) (by omega))
              linarith
        · dsimp [t2]
          rcases i with _ | i
          · simp only [↓reduceIte]
            have hle : z (k + 1) ≤ z j :=
              if h' : k + 1 = j then h' ▸ le_rfl else le_of_lt (nodal_mono hz (by omega) hjm)
            linarith
          · rw [if_neg (by omega)]
            split_ifs with h
            · have hle : z (k + (i + 1) + 1) ≤ z j :=
                if h' : k + (i + 1) + 1 = j then h' ▸ le_rfl
                else le_of_lt (nodal_mono hz (by omega) hjm)
              linarith [hz.2.2.1 (k + (i + 1)) (by omega)]
            · omega
      have hbt : b k ≤ t2 0 := by
        simp only [t2, ↓reduceIte]
        have : b k ≤ max (b k) (z k) := le_max_left _ _
        linarith
      obtain ⟨δ, hδ, hall⟩ := hopen_fin s0 (m - k) t2 (fun i => m - k - i) hs0 hsg2
      refine ⟨δ, hδ, fun s hs => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hs
      obtain ⟨hsp, hspos⟩ := hall s hs
      obtain ⟨zs, hzs⟩ := hpencil s hsp
      exact ⟨hsp, zs, hzs, hcount_gt s zs t2 hzs ht2 hbt hspos⟩
    have hAne : (Set.Ioi (0 : ℝ) ∩ A).Nonempty := by
      set w : ℕ → ℝ := fun j =>
        if j = 0 then q 0 - 1
        else if j ≤ k then (q (j - 1) + q j) / 2
        else b k
      have hw : ∀ j : ℕ, j < k + 1 → w j < w (j + 1) := by
        intro j hj
        dsimp [w]
        rcases j with _ | j
        · simp only [↓reduceIte]
          split_ifs with h
          · linarith [hu.2.2.1 0 (by omega)]
          · have hk0 : k = 0 := by omega
            subst hk0; linarith
        · have hle1 : j + 1 ≤ k := by omega
          simp only [Nat.add_one_ne_zero, hle1, ↓reduceIte, Nat.add_sub_cancel]
          split_ifs with h
          · linarith [hu.2.2.1 j (by omega), hu.2.2.1 (j + 1) (by omega)]
          · have hjk : j + 1 = k := by omega
            have hqj : q j < q k := by rw [← hjk]; exact hu.2.2.1 j (by omega)
            rw [hjk]; linarith
      have husg : ∀ j : ℕ, j ≤ k + 1 → 0 < (-1 : ℝ) ^ (m - j) * u.eval (w j) := by
        intro j hj
        refine nodal_sign hu j (by omega) (w j) (fun i hi => ?_) (fun i hji him => ?_)
        · dsimp [w]
          rcases j with _ | j
          · omega
          · rw [if_neg (by omega)]
            split_ifs with h
            · simp only [Nat.add_sub_cancel]
              have hle : q i ≤ q j :=
                if h' : i = j then h' ▸ le_rfl else le_of_lt (nodal_mono hu (by omega) (by omega))
              linarith [hu.2.2.1 j (by omega)]
            · have hjk : j = k := by omega
              have hle : q i ≤ q k :=
                if h' : i = k then h' ▸ le_rfl else le_of_lt (nodal_mono hu (by omega) hkm)
              linarith
        · dsimp [w]
          rcases j with _ | j
          · simp only [↓reduceIte]
            have hle : q 0 ≤ q i :=
              if h' : 0 = i then h' ▸ le_rfl else le_of_lt (nodal_mono hu (by omega) him)
            linarith
          · rw [if_neg (by omega)]
            split_ifs with h
            · simp only [Nat.add_sub_cancel]
              have hle : q (j + 1) ≤ q i :=
                if h' : j + 1 = i then h' ▸ le_rfl else le_of_lt (nodal_mono hu (by omega) him)
              linarith [hu.2.2.1 j (by omega)]
            · have hjk : j = k := by omega
              exact lt_trans (nodal_mono hv (show k < i by omega) (by omega))
                (hgt i (by omega) him)
      have hsmall : ∀ j : ℕ, j ≤ k + 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ →
          0 < (-1 : ℝ) ^ (m - j) * (u + Polynomial.C s * v).eval (w j) := by
        intro j hj
        set c0 := (-1 : ℝ) ^ (m - j) * u.eval (w j)
        have hc0 : 0 < c0 := husg j hj
        set M := |v.eval (w j)| + 1
        refine ⟨c0 / (2 * M), by positivity, fun s hs hsd => ?_⟩
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, mul_add]
        have habs : |(-1 : ℝ) ^ (m - j) * (s * v.eval (w j))| < c0 / 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hs]
          calc
            s * |v.eval (w j)| ≤ s * M := mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hs.le
            _ < (c0 / (2 * M)) * M := mul_lt_mul_of_pos_right hsd (by positivity)
            _ = c0 / 2 := by field_simp [show M ≠ 0 by positivity]
        linarith [neg_abs_le ((-1 : ℝ) ^ (m - j) * (s * v.eval (w j)))]
      choose d hd using hsmall
      let df2 : ℕ → ℝ := fun j => if hj : j ≤ k + 1 then d j hj else 1
      let D : ℝ := (Finset.range (k + 2)).inf' ⟨0, by simp⟩ df2
      have hDp : 0 < D := by
        refine (Finset.lt_inf'_iff _).mpr fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp only [df2, dif_pos (show j ≤ k + 1 by omega)]
        exact (hd j (by omega)).1
      set s1 := D / 2
      have hs1 : 0 < s1 := by positivity
      have hdeg1 : (u + Polynomial.C s1 * v).natDegree = m + 1 := by
        obtain ⟨_, hz⟩ := hpencil s1 hs1; exact hz.1
      have hlc1 : 0 < (u + Polynomial.C s1 * v).leadingCoeff := by
        obtain ⟨_, hz⟩ := hpencil s1 hs1; exact hz.2.1
      obtain ⟨x0, hx0, hx0pos⟩ := poly_neg_infty_pos hdeg1 hlc1 (w 0)
      set t : ℕ → ℝ := fun i => if i = 0 then x0 else w (i - 1)
      have ht : ∀ i : ℕ, i < k + 2 → t i < t (i + 1) := by
        intro i hi; dsimp [t]
        rcases i with _ | i
        · simpa using hx0
        · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact hw i (by omega)
      have htsg : ∀ i : ℕ, i ≤ k + 2 →
          0 < (-1 : ℝ) ^ (m + 1 - i) * (u + Polynomial.C s1 * v).eval (t i) := by
        intro i hi; dsimp [t]
        rcases i with _ | i
        · simpa using hx0pos
        · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            show m + 1 - (i + 1) = m - i by omega]
          have hdi : D ≤ d i (by omega) := by
            have hle : D ≤ df2 i := Finset.inf'_le df2 (Finset.mem_range.mpr (by omega))
            simpa only [df2, dif_pos (show i ≤ k + 1 by omega)] using hle
          exact (hd i (by omega)).2 s1 hs1 (by dsimp [s1]; linarith)
      obtain ⟨z1, hz1⟩ := hpencil s1 hs1
      have hres := hcount_lt s1 z1 (k + 2) t hz1 (by omega) (by omega) ht htsg
      have htk : t (k + 2) = b k := by
        change (if k + 2 = 0 then x0 else w (k + 1)) = b k
        rw [if_neg (by omega)]
        change (if k + 1 = 0 then q 0 - 1 else if k + 1 ≤ k then (q k + q (k + 1)) / 2 else b k) =
          b k
        rw [if_neg (by omega), if_neg (by omega)]
      rw [htk] at hres
      exact ⟨s1, hs1, hs1, z1, hz1, hres⟩
    have hBne : (Set.Ioi (0 : ℝ) ∩ B).Nonempty := by
      set t : ℕ → ℝ := fun i =>
        if i < m - k then (b (k + i) + b (k + i + 1)) / 2 else b m + 1
      have ht : ∀ i : ℕ, i < m - k → t i < t (i + 1) := by
        intro i hi; dsimp [t]; rw [if_pos hi]
        split_ifs with h
        · rw [show k + (i + 1) = k + i + 1 by omega]
          linarith [hv.2.2.1 (k + i) (by omega), hv.2.2.1 (k + i + 1) (by omega)]
        · have hkim : k + i + 1 = m := by omega
          rw [← hkim]; linarith [hv.2.2.1 (k + i) (by omega)]
      have hbt : b k ≤ t 0 := by
        simp only [t, show 0 < m - k by omega, ↓reduceIte, add_zero]
        linarith [hv.2.2.1 k (by omega)]
      have hvsg : ∀ i : ℕ, i ≤ m - k → 0 < (-1 : ℝ) ^ (m - k - i) * v.eval (t i) := by
        intro i hi
        rw [show m - k - i = m + 1 - (k + 1 + i) by omega]
        refine nodal_sign hv (k + 1 + i) (by omega) (t i) (fun j hj => ?_) (fun j hji hjm => ?_)
        · dsimp [t]; split_ifs with h
          · have hle : b j ≤ b (k + i) :=
              if h' : j = k + i then h' ▸ le_rfl else le_of_lt (nodal_mono hv (by omega) (by omega))
            linarith [hv.2.2.1 (k + i) (by omega)]
          · have hle : b j ≤ b m :=
              if h' : j = m then h' ▸ le_rfl else le_of_lt (nodal_mono hv (by omega) (by omega))
            linarith
        · dsimp [t]; split_ifs with h
          · have hle : b (k + i + 1) ≤ b j :=
              if h' : k + i + 1 = j then h' ▸ le_rfl else le_of_lt (nodal_mono hv (by omega) hjm)
            linarith [hv.2.2.1 (k + i) (by omega)]
          · omega
      have hlarge : ∀ i : ℕ, i ≤ m - k → ∃ S : ℝ, 0 < S ∧ ∀ s : ℝ, S < s →
          0 < (-1 : ℝ) ^ (m - k - i) * (u + Polynomial.C s * v).eval (t i) := by
        intro i hi
        set c0 := (-1 : ℝ) ^ (m - k - i) * v.eval (t i)
        have hc0 : 0 < c0 := hvsg i hi
        set U := |u.eval (t i)| + 1
        refine ⟨U / c0, by positivity, fun s hs => ?_⟩
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, mul_add]
        have h1 : (-1 : ℝ) ^ (m - k - i) * (s * v.eval (t i)) = s * c0 := by dsimp [c0]; ring
        have h2 : U < s * c0 := (div_lt_iff₀ hc0).mp hs
        have h3 : |(-1 : ℝ) ^ (m - k - i) * u.eval (t i)| < U := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; dsimp [U]; linarith
        linarith [neg_abs_le ((-1 : ℝ) ^ (m - k - i) * u.eval (t i))]
      choose S hS using hlarge
      let sf : ℕ → ℝ := fun i => if hi : i ≤ m - k then S i hi else 1
      let Smax : ℝ := (Finset.range (m - k + 1)).sup' ⟨0, by simp⟩ sf
      set s2 := max 1 Smax + 1
      have hs2 : 0 < s2 := by linarith [le_max_left 1 Smax]
      obtain ⟨z2, hz2⟩ := hpencil s2 hs2
      refine ⟨s2, hs2, hs2, z2, hz2, hcount_gt s2 z2 t hz2 ht hbt fun i hi => ?_⟩
      have hle : S i hi ≤ Smax := by
        have h1 : sf i ≤ Smax := Finset.le_sup' sf (Finset.mem_range.mpr (by omega))
        simpa only [sf, dif_pos hi] using h1
      exact (hS i hi).2 s2 (by linarith [le_max_right 1 Smax])
    have hcov : Set.Ioi (0 : ℝ) ⊆ A ∪ B := by
      intro s hs
      rw [Set.mem_Ioi] at hs
      obtain ⟨z, hz⟩ := hpencil s hs
      have hne : z (k + 1) ≠ b k := fun he =>
        hps_bk s ((hz.2.2.2.2 (b k)).mpr ⟨k + 1, by omega, he.symm⟩)
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact Or.inl ⟨hs, z, hz, h1⟩
      · exact Or.inr ⟨hs, z, hz, h2⟩
    have hdisj : Disjoint (Set.Ioi (0 : ℝ) ∩ A) (Set.Ioi (0 : ℝ) ∩ B) := by
      refine Set.disjoint_left.mpr ?_
      rintro s ⟨_, _, z1, hz1, h1⟩ ⟨_, _, z2, hz2, h2⟩
      have heq := nodal_unique hz1 hz2 (k + 1) (by omega)
      linarith
    obtain ⟨x, hxI, hxAB⟩ :=
      (isPreconnected_Ioi (a := (0 : ℝ))) A B hAopen hBopen hcov hAne hBne
    exact Set.disjoint_left.mp hdisj ⟨hxI, hxAB.1⟩ ⟨hxI, hxAB.2⟩

private theorem log_deriv_laguerre_eq {p : Polynomial ℝ} {m : ℕ} {u : ℕ → ℝ}
    (hp : HasNodalRoots p m u) {x : ℝ} (hx : x ≠ 0) (hpx : p.eval x ≠ 0) :
    (Polynomial.X * p.derivative + (Polynomial.X + 1) * p).eval x / (x * p.eval x) =
      1 + x⁻¹ + ∑ i ∈ Finset.range m, (x - u i)⁻¹ := by
  have h1 : (Polynomial.X * p.derivative + (Polynomial.X + 1) * p).eval x / (x * p.eval x) =
      1 + x⁻¹ + p.derivative.eval x / p.eval x := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one]
    field_simp [hx, hpx]
    ring
  rw [h1]
  congr 1
  rw [nodal_factor hp, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, mul_div_mul_left _ _ (ne_of_gt hp.2.1)]
  have hlog : ∀ s : Finset ℕ, (∀ i ∈ s, x - u i ≠ 0) →
      (Polynomial.derivative (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i)))).eval x /
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i))).eval x =
      ∑ i ∈ s, (x - u i)⁻¹ := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s hna ih =>
      have ha : x - u a ≠ 0 := hs a (Finset.mem_insert_self a s)
      have hss : ∀ i ∈ s, x - u i ≠ 0 := fun i hi => hs i (Finset.mem_insert_of_mem hi)
      have hps : (∏ i ∈ s, (Polynomial.X - Polynomial.C (u i))).eval x ≠ 0 := by
        rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
        intro i hi; simpa using hss i hi
      rw [Finset.prod_insert hna, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C,
        one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.sum_insert hna,
        ← ih hss]
      field_simp [ha, hps]
  exact hlog (Finset.range m) fun i hi h0 =>
    hpx ((hp.2.2.2.2 x).mpr ⟨i, Finset.mem_range.mp hi, by linarith⟩)

private theorem laguerre_op_sign_at_roots {f g : Polynomial ℝ} {m : ℕ} (hm : 1 ≤ m) {q b r : ℕ → ℝ}
    (hf : HasNodalRoots f m q) (hg : HasNodalRoots g m b)
    (hLg : HasNodalRoots (Polynomial.X * g.derivative + (Polynomial.X + 1) * g) (m + 1) r)
    (hrneg : ∀ k : ℕ, k < m + 1 → r k < 0)
    (hrb : ∀ j : ℕ, j < m → r j < b j ∧ b j < r (j + 1))
    (hinter : ∀ i : ℕ, i < m → q i < b i ∧ (i + 1 < m → b i < q (i + 1))) :
    ∀ k : ℕ, k < m + 1 →
      0 < (-1 : ℝ) ^ (m - k) *
        (Polynomial.X * f.derivative + (Polynomial.X + 1) * f).eval (r k) := by
  set Lf := Polynomial.X * f.derivative + (Polynomial.X + 1) * f
  set Lg := Polynomial.X * g.derivative + (Polynomial.X + 1) * g
  intro k hk
  set x := r k
  have hxneg : x < 0 := hrneg k hk
  have hlo_b : ∀ i : ℕ, i < k → b i < x := fun i hi =>
    lt_of_lt_of_le (hrb i (by omega)).2
      (if h' : i + 1 = k then h' ▸ le_rfl else le_of_lt (nodal_mono hLg (by omega) hk))
  have hhi_b : ∀ i : ℕ, k ≤ i → i < m → x < b i := fun i hki him =>
    lt_of_le_of_lt
      (if h' : k = i then h' ▸ le_rfl else le_of_lt (nodal_mono hLg (by omega) (by omega)))
      (hrb i him).1
  have hgx : g.eval x ≠ 0 := fun h0 => by
    obtain ⟨i, hi, hbi⟩ := (hg.2.2.2.2 x).mp h0
    by_cases hik : i < k
    · linarith [hlo_b i hik]
    · linarith [hhi_b i (by omega) hi]
  have hLg0 : 1 + x⁻¹ + ∑ i ∈ Finset.range m, (x - b i)⁻¹ = 0 := by
    rw [← log_deriv_laguerre_eq hg (ne_of_lt hxneg) hgx,
      (hLg.2.2.2.2 x).mpr ⟨k, hk, rfl⟩, zero_div]
  have hcase_lt : (∀ i : ℕ, k ≤ i → i < m → x < q i) → 0 < (-1 : ℝ) ^ (m - k) * Lf.eval x := by
    intro hhi_q
    have hlo_q : ∀ i : ℕ, i < k → q i < x := fun i hi =>
      lt_trans (hinter i (by omega)).1 (hlo_b i hi)
    have hfx_s : 0 < (-1 : ℝ) ^ (m - k) * f.eval x :=
      nodal_sign hf k (by omega) x hlo_q hhi_q
    have hfx : f.eval x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hfx_s; linarith
    have hsum : ∑ i ∈ Finset.range m, (x - q i)⁻¹ < ∑ i ∈ Finset.range m, (x - b i)⁻¹ := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun i hi => ?_
      have him := Finset.mem_range.mp hi
      have hqb := (hinter i him).1
      by_cases hik : i < k
      · exact (inv_lt_inv₀ (by linarith [hlo_q i hik]) (by linarith [hlo_b i hik])).mpr
          (by linarith)
      · exact (inv_lt_inv_of_neg (by linarith [hhi_q i (by omega) him])
          (by linarith [hhi_b i (by omega) him])).mpr (by linarith)
    have hneg_rat : Lf.eval x / (x * f.eval x) < 0 := by
      rw [log_deriv_laguerre_eq hf (ne_of_lt hxneg) hfx]; linarith
    have hxf_neg : (-1 : ℝ) ^ (m - k) * (x * f.eval x) < 0 := by nlinarith
    have hmul : Lf.eval x = (Lf.eval x / (x * f.eval x)) * (x * f.eval x) := by
      rw [div_mul_cancel₀ _ (mul_ne_zero (ne_of_lt hxneg) hfx)]
    rw [hmul]
    nlinarith
  by_cases hkm : k < m
  · rcases lt_trichotomy x (q k) with hlt | heq | hgt
    · exact hcase_lt fun i hki him => lt_of_lt_of_le hlt
        (if h' : k = i then h' ▸ le_rfl else le_of_lt (nodal_mono hf (by omega) him))
    · have hfk : f.eval x = 0 := heq ▸ (hf.2.2.2.2 (q k)).mpr ⟨k, hkm, rfl⟩
      have hfac := nodal_factor hf
      have hsp := (Finset.mul_prod_erase (Finset.range m)
        (fun i => Polynomial.X - Polynomial.C (q i)) (Finset.mem_range.mpr hkm)).symm
      rw [hsp, ← mul_assoc, mul_comm (Polynomial.C _), mul_assoc] at hfac
      have hdf : 0 < (-1 : ℝ) ^ (m - 1 - k) * f.derivative.eval (q k) := by
        set Rk := Polynomial.C f.leadingCoeff *
          ∏ i ∈ (Finset.range m).erase k, (Polynomial.X - Polynomial.C (q i))
        have hfR : f = (Polynomial.X - Polynomial.C (q k)) * Rk := hfac
        have hdev : f.derivative.eval (q k) = f.leadingCoeff *
            (∏ i ∈ (Finset.range m).erase k, (Polynomial.X - Polynomial.C (q i))).eval (q k) := by
          conv_lhs => rw [hfR]
          rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
            Polynomial.eval_add]
          have h0 : ((Polynomial.X - Polynomial.C (q k)) * Rk.derivative).eval (q k) = 0 := by simp
          rw [h0, add_zero]; dsimp only [Rk]; rw [Polynomial.eval_mul, Polynomial.eval_C]
        rw [hdev, Polynomial.eval_prod, ← mul_assoc, mul_comm ((-1 : ℝ) ^ _), mul_assoc]
        refine mul_pos hf.2.1 ?_
        have her : (Finset.range m).erase k = Finset.range k ∪ Finset.Ico (k + 1) m := by
          ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          omega
        have hdj : Disjoint (Finset.range k) (Finset.Ico (k + 1) m) :=
          Finset.disjoint_left.mpr fun i h1 h2 => by
            rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
        rw [her, Finset.prod_union hdj, mul_comm ((-1 : ℝ) ^ _), mul_assoc]
        refine mul_pos (Finset.prod_pos fun i hi => by
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          linarith [nodal_mono hf (Finset.mem_range.mp hi) hkm]) ?_
        have hc : (-1 : ℝ) ^ (m - 1 - k) = ∏ _i ∈ Finset.Ico (k + 1) m, (-1 : ℝ) := by
          rw [Finset.prod_const, Nat.card_Ico]; congr 1; omega
        rw [hc, ← Finset.prod_mul_distrib]
        refine Finset.prod_pos fun i hi => by
          rw [Finset.mem_Ico] at hi
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          linarith [nodal_mono hf (show k < i by omega) hi.2]
      dsimp [Lf]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_mul,
        hfk, mul_zero, add_zero, show m - k = (m - 1 - k) + 1 by omega, pow_succ, heq]
      have hqkneg : q k < 0 := heq ▸ hxneg
      nlinarith
    · have hlo_q : ∀ i : ℕ, i < k + 1 → q i < x := fun i hi =>
        lt_of_le_of_lt
          (if h' : i = k then h' ▸ le_rfl else le_of_lt (nodal_mono hf (by omega) hkm)) hgt
      have hhi_q : ∀ i : ℕ, k + 1 ≤ i → i < m → x < q i := fun i hki him =>
        lt_trans (hhi_b k le_rfl hkm)
          (lt_of_lt_of_le ((hinter k hkm).2 (by omega))
            (if h' : k + 1 = i then h' ▸ le_rfl else le_of_lt (nodal_mono hf (by omega) him)))
      have hfx_s : 0 < (-1 : ℝ) ^ (m - (k + 1)) * f.eval x :=
        nodal_sign hf (k + 1) (by omega) x hlo_q hhi_q
      have hfx : f.eval x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hfx_s; linarith
      have hshift : ∑ i ∈ Finset.range m, (x - b i)⁻¹ < ∑ i ∈ Finset.range m, (x - q i)⁻¹ := by
        obtain ⟨l, rfl⟩ : ∃ l : ℕ, m = l + 1 := ⟨m - 1, by omega⟩
        rw [Finset.sum_range_succ (fun i => (x - b i)⁻¹) l,
          Finset.sum_range_succ' (fun i => (x - q i)⁻¹) l]
        have hq0 : 0 < (x - q 0)⁻¹ := inv_pos.mpr (by linarith [hlo_q 0 (by omega)])
        have hbl : (x - b l)⁻¹ < 0 := inv_lt_zero.mpr (by linarith [hhi_b l (by omega) (by omega)])
        have hmid : ∑ i ∈ Finset.range l, (x - b i)⁻¹ ≤ ∑ i ∈ Finset.range l, (x - q (i + 1))⁻¹ :=
          Finset.sum_le_sum fun i hi => by
            have hil := Finset.mem_range.mp hi
            have hbqi := (hinter i (by omega)).2 (by omega)
            by_cases hik : i < k
            · have hpos1 : 0 < x - q (i + 1) := by linarith [hlo_q (i + 1) (by omega)]
              have hpos2 : 0 < x - b i := by linarith [hlo_b i (by omega)]
              exact le_of_lt ((inv_lt_inv₀ hpos2 hpos1).mpr (by linarith))
            · exact le_of_lt ((inv_lt_inv_of_neg (by linarith [hhi_b i (by omega) (by omega)])
                (by linarith [hhi_q (i + 1) (by omega) (by omega)])).mpr (by linarith))
        linarith
      have hpos_rat : 0 < Lf.eval x / (x * f.eval x) := by
        rw [log_deriv_laguerre_eq hf (ne_of_lt hxneg) hfx]; linarith
      have hxf_pos : 0 < (-1 : ℝ) ^ (m - k) * (x * f.eval x) := by
        rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ]
        nlinarith
      have hmul : Lf.eval x = (Lf.eval x / (x * f.eval x)) * (x * f.eval x) := by
        rw [div_mul_cancel₀ _ (mul_ne_zero (ne_of_lt hxneg) hfx)]
      rw [hmul]
      nlinarith
  · exact hcase_lt fun i hki him => by omega

private theorem hBneg_aux (m : ℕ) (v : ℕ → ℝ)
    (hv : HasNodalRoots (touchardPascal m m) m v) (i : ℕ) (hi : i < m) : v i < 0 := by
  refine lt_of_le_of_ne (hv.2.2.2.1 i hi) fun h0 => ?_
  have hz := (hv.2.2.2.2 0).mpr ⟨i, hi, h0.symm⟩
  unfold touchardPascal at hz
  simp only [Nat.sub_self, zero_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C] at hz
  rw [Finset.sum_range_succ' _ m] at hz
  have htail : ∑ j ∈ Finset.range m,
      (Nat.choose m (j + 1) : ℝ) *
        (Polynomial.map (Int.castRingHom ℝ) (touchardPoly (j + 1))).eval 0 = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, coeff_touchardPoly]; simp
  rw [htail, zero_add] at hz
  simp [touchardPoly] at hz

private theorem hBinter_aux (m : ℕ) (hm : 1 ≤ m) (v v' : ℕ → ℝ)
    (hv : HasNodalRoots (touchardPascal m m) m v)
    (hv' : HasNodalRoots (touchardPascal (m + 1) (m + 1)) (m + 1) v')
    (k : ℕ) (hk : k < m) : v' k < v k ∧ v k < v' (k + 1) := by
  obtain ⟨w, hw, hws⟩ := touchardPascal_nodal (m + 1) (by omega)
  have hmul : touchardPascal (m + 1) 0 = Polynomial.X * touchardPascal m m := by
    unfold touchardPascal
    simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
      map_one, one_mul, Nat.sub_zero, add_zero, Nat.sub_self, zero_add]
    have hB := congr_arg (Polynomial.map (Int.castRingHom ℝ)) (touchardPoly_binomial_recurrence m)
    simpa [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_C] using hB
  have hw0 : w 0 k = v k := by
    have h1 := nodal_unique (hw 0 (by omega))
      (by rw [hmul]; exact nodal_mul_X hv (hBneg_aux m v hv)) k (by omega)
    rwa [if_pos hk] at h1
  have hw1 : ∀ j : ℕ, j < m + 1 → w (m + 1) j = v' j := fun j hj =>
    nodal_unique (hw (m + 1) le_rfl) hv' j hj
  have hs := hws 0 (m + 1) (by omega) le_rfl
  rw [← hw0, ← hw1 k (by omega), ← hw1 (k + 1) (by omega)]
  exact ⟨hs.1 k (by omega) (by rw [hw0]; exact hBneg_aux m v hv k hk), hs.2 k (by omega)⟩

private theorem hpencil_split_aux (m : ℕ) (_ : 1 ≤ m) (s : ℝ) :
    pascalPencil s m m = pascalPencil 0 m m + Polynomial.C s * touchardPascal m m := by
  unfold pascalPencil touchardPascal
  simp only [Nat.sub_self, zero_add, map_zero, zero_mul, add_zero, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem touchard_and_pencil_laguerre_eq {n : ℕ} (hn : 2 ≤ n) :
    touchardPascal n n =
      Polynomial.X * (touchardPascal (n - 1) (n - 1)).derivative +
        (Polynomial.X + 1) * touchardPascal (n - 1) (n - 1) ∧
    pascalPencil 0 (n + 1) (n + 1) =
      (Polynomial.X * (pascalPencil 0 n n).derivative + (Polynomial.X + 1) * pascalPencil 0 n n) -
        Polynomial.X * pascalPencil 0 n n + touchardPascal n n := by
  have hBmul : ∀ m : ℕ, Polynomial.map (Int.castRingHom ℝ) (touchardPoly (m + 1)) =
      Polynomial.X * touchardPascal m m := fun m => by
    have := congr_arg (Polynomial.map (Int.castRingHom ℝ)) (touchardPoly_binomial_recurrence m)
    simpa [touchardPascal, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_C] using this
  have hAmul : ∀ m : ℕ, 1 ≤ m → Polynomial.map (Int.castRingHom ℝ) (revRowPoly m) =
      Polynomial.X * pascalPencil 0 m m := fun m hm => by
    have := pascalPencil_mul_X 0 hm
    have hp0 : pascalPencil 0 (m + 1) 0 = Polynomial.map (Int.castRingHom ℝ) (revRowPoly m) := by
      simp [pascalPencil]
    rwa [hp0] at this
  refine ⟨?_, ?_⟩
  · have h1 := congr_arg (Polynomial.map (Int.castRingHom ℝ)) (touchardPoly_diff_recurrence n)
    rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_add, ← Polynomial.derivative_map] at h1
    have hBn : Polynomial.map (Int.castRingHom ℝ) (touchardPoly n) =
        Polynomial.X * touchardPascal (n - 1) (n - 1) := by
      simpa [show n - 1 + 1 = n by omega] using hBmul (n - 1)
    rw [hBmul n, hBn, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul] at h1
    exact mul_left_cancel₀ Polynomial.X_ne_zero (by linear_combination h1)
  · have h1 := congr_arg (Polynomial.map (Int.castRingHom ℝ)) (revRowPoly_diff_recurrence n)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, ← Polynomial.derivative_map,
      hAmul (n + 1) (by omega), hAmul n (by omega), hBmul n,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul] at h1
    change Polynomial.X * pascalPencil 0 (n + 1) (n + 1) =
      Polynomial.X * (pascalPencil 0 n n + Polynomial.X * (pascalPencil 0 n n).derivative) +
        Polynomial.X * touchardPascal n n at h1
    exact mul_left_cancel₀ Polynomial.X_ne_zero (by linear_combination h1)

private theorem rev_touchard_double_sandwich : ∀ n : ℕ, 2 ≤ n →
    ∀ (q b b' : ℕ → ℝ),
      HasNodalRoots (pascalPencil 0 n n) (n - 1) q →
      HasNodalRoots (touchardPascal (n - 1) (n - 1)) (n - 1) b →
      HasNodalRoots (touchardPascal n n) n b' →
      ∀ k : ℕ, k < n - 1 →
        b' k < q k ∧ q k < b k ∧ b k < b' (k + 1) := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, n = M + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction M with
  | zero =>
    intro q b b' hq hb hb' k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have hq2 : pascalPencil 0 2 2 = Polynomial.X + 2 := by
      simp [pascalPencil, Finset.sum_range_succ, revRowPoly, revT, Nat.stirlingSecond]; ring
    have hb1 : touchardPascal 1 1 = Polynomial.X + 1 := by
      simp [touchardPascal, Finset.sum_range_succ, touchardPoly, Nat.stirlingSecond, add_comm]
    have hq0 : q 0 = -2 := by
      have : (pascalPencil 0 2 2).eval (-2) = 0 := by rw [hq2]; norm_num
      obtain ⟨j, hj, h⟩ := (hq.2.2.2.2 (-2)).mp this
      rcases show j = 0 by omega with rfl; exact h.symm
    have hb0 : b 0 = -1 := by
      have : (touchardPascal 1 1).eval (-1) = 0 := by rw [hb1]; norm_num
      obtain ⟨j, hj, h⟩ := (hb.2.2.2.2 (-1)).mp this
      rcases show j = 0 by omega with rfl; exact h.symm
    have hbb' := hBinter_aux 1 le_rfl b b' hb hb' 0 (by omega)
    have hlow := pencil_lower_root_bound hq hb' fun s hs => by
      obtain ⟨z, hz, _⟩ := pascalPencil_pos_nodal hs 2 (by omega)
      exact ⟨z 2, by rw [← hpencil_split_aux 2 (by omega) s]; exact hz 2 le_rfl⟩
    exact ⟨hlow 0 (by omega), by linarith, hbb'.2⟩
  | succ M ih =>
    set n := M + 2
    have hn : 2 ≤ n := by omega
    intro q' b' b'' hq' hb' hb''
    obtain ⟨a0, ha0, _⟩ := pascalPencil_zero_nodal n (by omega)
    obtain ⟨v0, hv0, _⟩ := touchardPascal_nodal (n - 1) (by omega)
    set f := pascalPencil 0 n n
    set g := touchardPascal (n - 1) (n - 1)
    set q := a0 n
    set b := v0 (n - 1)
    have hf : HasNodalRoots f (n - 1) q := ha0 n le_rfl
    have hg : HasNodalRoots g (n - 1) b := hv0 (n - 1) le_rfl
    have hprev := ih q b b' hf hg hb'
    obtain ⟨hLg_eq, hfn_eq⟩ := touchard_and_pencil_laguerre_eq hn
    set m := n - 1
    have hm : 1 ≤ m := by omega
    have hmn : m + 1 = n := by omega
    have hLg : HasNodalRoots (Polynomial.X * g.derivative + (Polynomial.X + 1) * g) (m + 1) b' := by
      dsimp only [g]; rwa [← hLg_eq, hmn]
    have hb'neg : ∀ k : ℕ, k < m + 1 → b' k < 0 := fun k hk => hBneg_aux n b' hb' k (by omega)
    have hrb : ∀ j : ℕ, j < m → b' j < b j ∧ b j < b' (j + 1) := fun j hj =>
      ⟨lt_trans (hprev j hj).1 (hprev j hj).2.1, (hprev j hj).2.2⟩
    have hinter : ∀ i : ℕ, i < m → q i < b i ∧ (i + 1 < m → b i < q (i + 1)) := fun i hi =>
      ⟨(hprev i hi).2.1, fun hi1 => lt_trans (hprev i hi).2.2 (hprev (i + 1) hi1).1⟩
    have hLf_sign := laguerre_op_sign_at_roots hm hf hg hLg hb'neg hrb hinter
    have hfn_sign : ∀ k : ℕ, k < n →
        0 < (-1 : ℝ) ^ (m - k) * (pascalPencil 0 (n + 1) (n + 1)).eval (b' k) := by
      intro k hk
      have hb'0 : (touchardPascal n n).eval (b' k) = 0 := (hb'.2.2.2.2 (b' k)).mpr ⟨k, hk, rfl⟩
      rw [hfn_eq, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, hb'0, add_zero]
      have h1 := hLf_sign k (by omega)
      have hfs : 0 < (-1 : ℝ) ^ (m - k) * f.eval (b' k) :=
        nodal_sign hf k (by omega) (b' k)
          (fun i hi => lt_of_lt_of_le (lt_trans (hprev i (by omega)).2.1 (hprev i (by omega)).2.2)
            (if h' : i + 1 = k then h' ▸ le_rfl else le_of_lt (nodal_mono hb' (by omega) hk)))
          (fun i hki him => lt_of_le_of_lt
            (if h' : k = i then h' ▸ le_rfl else le_of_lt (nodal_mono hb' (by omega) (by omega)))
            (hprev i him).1)
      have hbn : b' k < 0 := hb'neg k (by omega)
      nlinarith
    have hq'_lt_b' : ∀ k : ℕ, k < n → q' k < b' k ∧ (k + 1 < n → b' k < q' (k + 1)) := by
      have hw0 : ∃ z : ℝ, z < b' 0 ∧ (pascalPencil 0 (n + 1) (n + 1)).eval z = 0 := by
        obtain ⟨L, hL, hLpos⟩ := poly_neg_infty_pos hq'.1 hq'.2.1 (b' 0)
        have hb0s := hfn_sign 0 (by omega)
        have hneg : (-1 : ℝ) ^ (n + 1 - 1) * (pascalPencil 0 (n + 1) (n + 1)).eval (b' 0) < 0 := by
          rw [show n + 1 - 1 = (m - 0) + 1 by omega, pow_succ]; linarith
        obtain ⟨z, _, hzb, hz0⟩ := exists_root_between hL _ hLpos hneg
        exact ⟨z, hzb, hz0⟩
      have hwk : ∀ j : ℕ, j + 1 < n → ∃ z : ℝ, b' j < z ∧ z < b' (j + 1) ∧
          (pascalPencil 0 (n + 1) (n + 1)).eval z = 0 := by
        intro j hj
        have h1 := hfn_sign j (by omega)
        have h2 := hfn_sign (j + 1) hj
        have h2' : (-1 : ℝ) ^ (m - j) * (pascalPencil 0 (n + 1) (n + 1)).eval (b' (j + 1)) < 0 := by
          rw [show m - j = (m - (j + 1)) + 1 by omega, pow_succ]; linarith
        exact exists_root_between (hb'.2.2.1 j hj) _ h1 h2'
      obtain ⟨z0, hz0, hz0e⟩ := hw0
      have hwk' : ∀ j : ℕ, ∃ z : ℝ, j + 1 < n →
          b' j < z ∧ z < b' (j + 1) ∧ (pascalPencil 0 (n + 1) (n + 1)).eval z = 0 := fun j =>
        if hj : j + 1 < n then let ⟨z, h1, h2, h3⟩ := hwk j hj; ⟨z, fun _ => ⟨h1, h2, h3⟩⟩
        else ⟨0, fun h => absurd h hj⟩
      choose zm hzm using hwk'
      set w : ℕ → ℝ := fun k => if k = 0 then z0 else zm (k - 1)
      have hwinc : ∀ k : ℕ, k + 1 < n → w k < w (k + 1) := by
        intro k hk; dsimp [w]
        rcases k with _ | k
        · simp only [↓reduceIte]
          exact lt_trans hz0 (hzm 0 hk).1
        · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact lt_trans (hzm k (by omega)).2.1 (hzm (k + 1) hk).1
      have hwnp : ∀ k : ℕ, k < n → w k ≤ 0 := by
        intro k hk; dsimp [w]
        rcases k with _ | k
        · simp only [↓reduceIte]; linarith [hb'neg 0 (by omega)]
        · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          linarith [(hzm k hk).2.1, hb'neg (k + 1) (by omega)]
      have hwz : ∀ k : ℕ, k < n → (pascalPencil 0 (n + 1) (n + 1)).eval (w k) = 0 := by
        intro k hk; dsimp [w]
        rcases k with _ | k
        · exact hz0e
        · exact (hzm k hk).2.2
      have hq'n : HasNodalRoots (pascalPencil 0 (n + 1) (n + 1)) n q' := by
        simpa using hq'
      have hwnod := (nodal_of_roots _ n w hq'n.1 hq'n.2.1 hwinc hwnp hwz).1
      have heqw : ∀ k : ℕ, k < n → q' k = w k := nodal_unique hq'n hwnod
      intro k hk
      refine ⟨?_, fun hk1 => ?_⟩
      · rw [heqw k hk]; dsimp [w]
        rcases k with _ | k
        · exact hz0
        · exact (hzm k hk).2.1
      · rw [heqw (k + 1) hk1]; exact (hzm k hk1).1
    have hbb'' := hBinter_aux n (by omega) b' b'' hb' hb''
    have hq'n : HasNodalRoots (pascalPencil 0 (n + 1) (n + 1)) n q' := by simpa using hq'
    have hlow := pencil_lower_root_bound hq'n hb'' fun s hs => by
      obtain ⟨z, hz, _⟩ := pascalPencil_pos_nodal hs (n + 1) (by omega)
      exact ⟨z (n + 1), by rw [← hpencil_split_aux (n + 1) (by omega) s]; exact hz (n + 1) le_rfl⟩
    intro k hk
    have hk' : k < n := by omega
    exact ⟨hlow k hk', (hq'_lt_b' k hk').1, (hbb'' k hk').2⟩

/-- **Universal strict two-sided Touchard-Bell interlacing sandwich**: for every `n ≥ 2`, the
`n - 1` strictly negative zeros `r_i` of `R_n(x)` and the zeros `b*_i`, `b*'_{i}` of the
consecutive reciprocal Touchard-Stirling polynomials `B*_n(x)` and `B*_{n + 1}(x)` satisfy
`b*'_i < b*_i < r_i < b*'_{i + 1} < 0` for all `0 ≤ i < n - 1`. -/
theorem rowPoly_touchard_two_sided_sandwich {n : ℕ} (hn : 2 ≤ n) {r b b' : ℕ → ℝ}
    (hr : IsOrderedNegRoots (rowPoly n) (n - 1) r)
    (hb : IsOrderedNegRoots (recipStirlingPoly n) (n - 1) b)
    (hb' : IsOrderedNegRoots (recipStirlingPoly (n + 1)) n b') :
    ∀ i : ℕ, i < n - 1 → b' i < b i ∧ b i < r i ∧ r i < b' (i + 1) := by
  obtain ⟨u, hu, huneg, _⟩ := revRowPoly_div_X_nodal (n := n) (by omega)
  obtain ⟨v, hv, _⟩ := touchardPascal_nodal (n - 1) (by omega)
  obtain ⟨v', hv', _⟩ := touchardPascal_nodal n (by omega)
  have hsand := rev_touchard_double_sandwich n hn u (v (n - 1)) (v' n) hu
    (hv (n - 1) le_rfl) (hv' n le_rfl)
  have hvneg : ∀ k : ℕ, k < n - 1 → v (n - 1) k < 0 := fun k hk => by
    have h1 := (hsand k hk).2.2
    have h2 := (hv' n le_rfl).2.2.2.1 (k + 1) (by omega)
    linarith
  have hv'neg : ∀ k : ℕ, k < n → v' n k < 0 := fun k hk =>
    lt_of_le_of_ne ((hv' n le_rfl).2.2.2.1 k hk) fun h0 => by
      have hz := ((hv' n le_rfl).2.2.2.2 0).mpr ⟨k, hk, h0.symm⟩
      unfold touchardPascal at hz
      simp only [Nat.sub_self, zero_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C] at hz
      rw [Finset.sum_range_succ' _ n] at hz
      have ht : ∑ j ∈ Finset.range n,
          (Nat.choose n (j + 1) : ℝ) *
            (Polynomial.map (Int.castRingHom ℝ) (touchardPoly (j + 1))).eval 0 = 0 :=
        Finset.sum_eq_zero fun j _ => by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, coeff_touchardPoly]; simp
      rw [ht, zero_add] at hz
      simp [touchardPoly] at hz
  have hrec_eq : ∀ (p : Polynomial ℤ) (m : ℕ) (w y : ℕ → ℝ) (Q : Polynomial ℝ),
      0 < (Polynomial.map (Int.castRingHom ℝ) p).leadingCoeff →
      IsOrderedNegRoots p m w →
      HasNodalRoots Q m y →
      (∀ k : ℕ, k < m → y k < 0) →
      (∀ x : ℝ, x ≠ 0 → Polynomial.aeval x p = x ^ m * Q.eval x⁻¹) →
      ∀ j : ℕ, j < m → w j = (y (m - 1 - j))⁻¹ := by
    intro p m w y Q hlc hw hy hyneg hev j hj
    have hcan : IsOrderedNegRoots p m (fun l => (y (m - 1 - l))⁻¹) := by
      refine ⟨hw.1, fun l hl => ?_, fun l hl => inv_lt_zero.mpr (hyneg _ (by omega)), fun x => ?_⟩
      · refine (inv_lt_inv_of_neg (hyneg _ (by omega)) (hyneg _ (by omega))).mpr ?_
        rw [show m - 1 - l = (m - 1 - (l + 1)) + 1 by omega]
        exact hy.2.2.1 _ (by omega)
      · constructor
        · intro hx
          have hxnz : x ≠ 0 := fun h0 => by
            obtain ⟨l, hl, hxl⟩ := (hw.2.2.2 x).mp hx; linarith [hw.2.2.1 l hl]
          rw [hev x hxnz, mul_eq_zero] at hx
          obtain ⟨l, hl, hxl⟩ := (hy.2.2.2.2 x⁻¹).mp (hx.resolve_left (pow_ne_zero m hxnz))
          exact ⟨m - 1 - l, by omega, by
            dsimp only; rw [show m - 1 - (m - 1 - l) = l by omega, ← hxl, inv_inv]⟩
        · rintro ⟨l, hl, rfl⟩
          have hnz : (y (m - 1 - l))⁻¹ ≠ 0 := inv_ne_zero (ne_of_lt (hyneg _ (by omega)))
          rw [hev _ hnz, inv_inv, (hy.2.2.2.2 _).mpr ⟨m - 1 - l, by omega, rfl⟩, mul_zero]
    exact nodal_unique (isOrderedNegRoots_factor hw hlc).1
      (isOrderedNegRoots_factor hcan hlc).1 j hj
  have hstlc : ∀ m : ℕ, 1 ≤ m →
      0 < (Polynomial.map (Int.castRingHom ℝ) (recipStirlingPoly m)).leadingCoeff := by
    intro m hm
    rw [Polynomial.leadingCoeff, recipStirlingPoly_real_natDegree hm, Polynomial.coeff_map,
      coeff_recipStirlingPoly, if_pos (by omega), show m - (m - 1) = 1 by omega]
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, m = l + 1 := ⟨m - 1, by omega⟩
    simp [Nat.stirlingSecond_one_right]
  have hreq := hrec_eq (rowPoly n) (n - 1) r u (pascalPencil 0 n n)
    (rowPoly_real_leadingCoeff_pos (by omega)) hr hu huneg
    (fun x hx => rowPoly_eval_eq_rev (by omega) hx)
  have hbeq := hrec_eq (recipStirlingPoly n) (n - 1) b (v (n - 1)) (touchardPascal (n - 1) (n - 1))
    (hstlc n (by omega)) hb (hv (n - 1) le_rfl) hvneg
    (fun x hx => recipStirlingPoly_eval_eq_touchard (by omega) hx)
  have hb'eq := hrec_eq (recipStirlingPoly (n + 1)) n b' (v' n) (touchardPascal n n)
    (hstlc (n + 1) (by omega)) hb' (hv' n le_rfl) hv'neg
    (fun x hx => by
      simpa using recipStirlingPoly_eval_eq_touchard (n := n + 1) (by omega) hx)
  intro i hi
  rw [hreq i hi, hbeq i hi, hb'eq i (by omega), hb'eq (i + 1) (by omega)]
  set k := n - 2 - i
  have hk : k < n - 1 := by omega
  obtain ⟨h1, h2, h3⟩ := hsand k hk
  rw [show n - 1 - 1 - i = k by omega, show n - 1 - i = k + 1 by omega,
    show n - 1 - (i + 1) = k by omega]
  exact ⟨(inv_lt_inv_of_neg (hv'neg (k + 1) (by omega)) (hvneg k hk)).mpr h3,
    (inv_lt_inv_of_neg (hvneg k hk) (huneg k hk)).mpr h2,
    (inv_lt_inv_of_neg (huneg k hk) (hv'neg k (by omega))).mpr h1⟩

private theorem nodal_deriv_neg {p : Polynomial ℝ} {d : ℕ} (hd : 1 ≤ d) {r : ℕ → ℝ}
    (hp : HasNodalRoots p d r) (hneg : ∀ i : ℕ, i < d → r i < 0) :
    ∃ r' : ℕ → ℝ, HasNodalRoots p.derivative (d - 1) r' ∧
      (∀ i : ℕ, i < d - 1 → r' i < 0) := by
  have hpnz : p ≠ 0 := fun h => by
    have := hp.2.1; rw [h, Polynomial.leadingCoeff_zero] at this; linarith
  have hdeg : p.derivative.natDegree = d - 1 := by
    rw [Polynomial.natDegree_derivative, hp.1]
  have hlc : 0 < p.derivative.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_derivative,
      show d - 1 + 1 = d by omega, ← hp.1, ← Polynomial.leadingCoeff, hp.1]
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have : (d - 1 : ℕ) + (1 : ℝ) = (d : ℝ) := by
      exact_mod_cast (show (d - 1) + 1 = d by omega)
    nlinarith [hp.2.1]
  have hmid : ∀ i : ℕ, ∃ z : ℝ, i < d - 1 →
      r i < z ∧ z < r (i + 1) ∧ p.derivative.eval z = 0 := by
    intro i
    by_cases hi : i < d - 1
    · have h1 := (hp.2.2.2.2 (r i)).mpr ⟨i, by omega, rfl⟩
      have h2 := (hp.2.2.2.2 (r (i + 1))).mpr ⟨i + 1, by omega, rfl⟩
      obtain ⟨z, hz, hdz⟩ :=
        exists_deriv_eq_zero (hp.2.2.1 i (by omega)) p.continuous.continuousOn (h1.trans h2.symm)
      rw [Polynomial.deriv] at hdz
      exact ⟨z, fun _ => ⟨hz.1, hz.2, hdz⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose r' hr' using hmid
  have hinc : ∀ i : ℕ, i + 1 < d - 1 → r' i < r' (i + 1) := fun i hi =>
    lt_trans (hr' i (by omega)).2.1 (hr' (i + 1) hi).1
  have hr'neg : ∀ i : ℕ, i < d - 1 → r' i < 0 := fun i hi =>
    lt_trans (hr' i hi).2.1 (hneg (i + 1) (by omega))
  exact ⟨r', (nodal_of_roots _ (d - 1) r' hdeg hlc hinc
    (fun i hi => le_of_lt (hr'neg i hi)) (fun i hi => (hr' i hi).2.2)).1, hr'neg⟩

private theorem poly_newton_ulc {p : Polynomial ℝ} {d : ℕ} {r : ℕ → ℝ}
    (hp : HasNodalRoots p d r) (hneg : ∀ i : ℕ, i < d → r i < 0)
    (hpos_c0 : 0 < p.coeff 0) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ d) :
    (d - k + 1 : ℝ) * (k + 1 : ℝ) * p.coeff (k - 1) * p.coeff (k + 1) <
      (d - k : ℝ) * (k : ℝ) * (p.coeff k) ^ 2 := by
  have hiter : ∀ (t : ℕ) (q : Polynomial ℝ) (m : ℕ) (u : ℕ → ℝ),
      t ≤ m → HasNodalRoots q m u → (∀ i : ℕ, i < m → u i < 0) →
      ∃ u' : ℕ → ℝ, HasNodalRoots (Polynomial.derivative^[t] q) (m - t) u' ∧
        (∀ i : ℕ, i < m - t → u' i < 0) := by
    intro t
    induction t with
    | zero => intro q m u _ hq hqn; exact ⟨u, hq, hqn⟩
    | succ t ih =>
      intro q m u htm hq hqn
      obtain ⟨u1, hu1, hu1n⟩ := nodal_deriv_neg (by omega) hq hqn
      rw [Function.iterate_succ_apply]
      obtain ⟨u2, hu2, hu2n⟩ := ih q.derivative (m - 1) u1 (by omega) hu1 hu1n
      rw [show m - 1 - t = m - (t + 1) by omega] at hu2 hu2n
      exact ⟨u2, hu2, hu2n⟩
  have hcoeff_iter : ∀ (t : ℕ) (q : Polynomial ℝ) (j : ℕ),
      (Polynomial.derivative^[t] q).coeff j =
        (Nat.descFactorial (j + t) t : ℝ) * q.coeff (j + t) := by
    intro t
    induction t with
    | zero => intro q j; simp
    | succ t ih =>
      intro q j
      rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih,
        show j + 1 + t = j + (t + 1) by omega, Nat.descFactorial_succ,
        show j + (t + 1) - t = j + 1 by omega]
      push_cast
      ring
  obtain ⟨u1, hu1, hu1n⟩ := hiter (k - 1) p d r (by omega) hp hneg
  set p1 := Polynomial.derivative^[k - 1] p
  set m := d - (k - 1)
  have hm2 : 2 ≤ m := by omega
  have hp1_c0 : 0 < p1.coeff 0 := by
    by_cases hk1' : k = 1
    · subst hk1'; simpa [p1] using hpos_c0
    · have hev := nodal_sign hu1 m le_rfl 0 (fun i hi => hu1n i hi) (by intro i h1 h2; omega)
      simpa [← Polynomial.coeff_zero_eq_eval_zero] using hev
  set p2 : Polynomial ℝ :=
    ∑ j ∈ Finset.range (m + 1), Polynomial.C (p1.coeff (m - j)) * Polynomial.X ^ j
  have hp2_coeff : ∀ j : ℕ, p2.coeff j = if j ≤ m then p1.coeff (m - j) else 0 := by
    intro j; simp [p2, Polynomial.coeff_X_pow]
  have hp2_deg : p2.natDegree = m := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
        rw [hp2_coeff, if_neg (by omega)]) ?_
    rw [hp2_coeff, if_pos le_rfl, Nat.sub_self]
    exact ne_of_gt hp1_c0
  have hp2_lc : 0 < p2.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hp2_deg, hp2_coeff, if_pos le_rfl, Nat.sub_self]; exact hp1_c0
  have hp2_eval : ∀ x : ℝ, x ≠ 0 → p2.eval x = x ^ m * p1.eval x⁻¹ := by
    intro x hx
    rw [Polynomial.eval_eq_sum_range, hp2_deg, Polynomial.eval_eq_sum_range, hu1.1, Finset.mul_sum,
      ← Finset.sum_range_reflect (fun j => p2.coeff j * x ^ j) (m + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := by rw [Finset.mem_range] at hj; omega
    rw [show m + 1 - 1 - j = m - j by omega, hp2_coeff, if_pos (by omega),
      Nat.sub_sub_self hjm]
    have hpow : x ^ m * (x⁻¹) ^ j = x ^ (m - j) := by
      conv_lhs => rw [show m = (m - j) + j by omega]
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
    linear_combination p1.coeff j * hpow.symm
  set u2 : ℕ → ℝ := fun i => (u1 (m - 1 - i))⁻¹
  have hu2n : ∀ i : ℕ, i < m → u2 i < 0 := fun i hi => inv_lt_zero.mpr (hu1n _ (by omega))
  have hu2 : HasNodalRoots p2 m u2 := by
    refine (nodal_of_roots p2 m u2 hp2_deg hp2_lc (fun i hi => ?_)
      (fun i hi => le_of_lt (hu2n i hi)) (fun i hi => ?_)).1
    · refine (inv_lt_inv_of_neg (hu1n _ (by omega)) (hu1n _ (by omega))).mpr ?_
      rw [show m - 1 - i = (m - 1 - (i + 1)) + 1 by omega]
      exact hu1.2.2.1 _ (by omega)
    · rw [hp2_eval (u2 i) (ne_of_lt (hu2n i hi))]
      dsimp [u2]
      rw [inv_inv, (hu1.2.2.2.2 _).mpr ⟨m - 1 - i, by omega, rfl⟩, mul_zero]
  obtain ⟨z, hz, _⟩ := hiter (m - 2) p2 m u2 (by omega) hu2 hu2n
  set Q := Polynomial.derivative^[m - 2] p2
  have hQ2 : HasNodalRoots Q 2 z := by rwa [show m - (m - 2) = 2 by omega] at hz
  have hfac := nodal_factor hQ2
  have hpr : ∏ i ∈ Finset.range 2, (Polynomial.X - Polynomial.C (z i)) =
      Polynomial.X ^ 2 - Polynomial.C (z 0 + z 1) * Polynomial.X + Polynomial.C (z 0 * z 1) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    simp only [map_add, map_mul]; ring
  rw [hpr] at hfac
  set A := Q.coeff 2
  set B := Q.coeff 1
  set C := Q.coeff 0
  have hAp : 0 < A := by
    have := hQ2.2.1; rwa [Polynomial.leadingCoeff, hQ2.1] at this
  have hB : B = -A * (z 0 + z 1) := by
    have hlcA : Q.leadingCoeff = A := by rw [Polynomial.leadingCoeff, hQ2.1]
    have := congr_arg (fun f => f.coeff 1) hfac
    rw [hlcA] at this
    dsimp [B]
    rw [this]
    simp [sub_eq_add_neg, mul_add]
    ring
  have hC : C = A * (z 0 * z 1) := by
    have hlcA : Q.leadingCoeff = A := by rw [Polynomial.leadingCoeff, hQ2.1]
    have := congr_arg (fun f => f.coeff 0) hfac
    rw [hlcA] at this
    dsimp [C]
    rw [this]
    simp [sub_eq_add_neg, mul_add]
  have hdisc : 4 * A * C < B ^ 2 := by
    have hzlt : z 0 < z 1 := hQ2.2.2.1 0 (by omega)
    have hid : B ^ 2 - 4 * A * C = A ^ 2 * (z 1 - z 0) ^ 2 := by rw [hB, hC]; ring
    have hpos : 0 < A ^ 2 * (z 1 - z 0) ^ 2 :=
      mul_pos (sq_pos_of_pos hAp) (sq_pos_of_pos (by linarith))
    linarith
  set F1 := (Nat.factorial (m - 2) : ℝ)
  set F2 := (Nat.factorial (k - 1) : ℝ)
  have hF1p : 0 < F1 := Nat.cast_pos.mpr (Nat.factorial_pos (m - 2))
  have hF2p : 0 < F2 := Nat.cast_pos.mpr (Nat.factorial_pos (k - 1))
  have hdesc_self : ∀ n : ℕ, (Nat.descFactorial n n : ℝ) = (Nat.factorial n : ℝ) := fun n => by
    rw [Nat.descFactorial_self]
  have hAeq : A = (m : ℝ) * (m - 1 : ℝ) / 2 * F1 * F2 * p.coeff (k - 1) := by
    dsimp [A, Q]
    rw [hcoeff_iter, show 2 + (m - 2) = m by omega, hp2_coeff, if_pos le_rfl, Nat.sub_self]
    dsimp [p1]
    rw [hcoeff_iter, zero_add, hdesc_self]
    have hd1 : (Nat.descFactorial m (m - 2) : ℝ) = (m : ℝ) * (m - 1 : ℝ) / 2 * F1 := by
      have h1 := Nat.factorial_mul_descFactorial (show m - 2 ≤ m by omega)
      rw [show m - (m - 2) = 2 by omega, Nat.factorial_two] at h1
      have h2 : m.factorial = m * (m - 1) * (m - 2).factorial := by
        have hrec : ∀ l : ℕ, (l + 2).factorial = (l + 2) * (l + 1) * l.factorial := fun l => by
          rw [Nat.factorial_succ, Nat.factorial_succ]; ring
        simpa only [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] using
          hrec (m - 2)
      have h1' : (2 : ℝ) * (Nat.descFactorial m (m - 2) : ℝ) =
          (m : ℝ) * ((m - 1 : ℕ) : ℝ) * F1 := by
        dsimp [F1]; rw [h2] at h1; exact_mod_cast h1
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hm1] at h1'
      linarith
    rw [hd1]; dsimp [F2]; ring
  have hBeq : B = (m - 1 : ℝ) * (k : ℝ) * F1 * F2 * p.coeff k := by
    dsimp [B, Q]
    rw [hcoeff_iter, show 1 + (m - 2) = m - 1 by omega, hp2_coeff, if_pos (by omega),
      show m - (m - 1) = 1 by omega]
    dsimp [p1]
    rw [hcoeff_iter, show 1 + (k - 1) = k by omega]
    have hd1 : (Nat.descFactorial (m - 1) (m - 2) : ℝ) = (m - 1 : ℝ) * F1 := by
      have h1 := Nat.factorial_mul_descFactorial (show m - 2 ≤ m - 1 by omega)
      rw [show m - 1 - (m - 2) = 1 by omega, Nat.factorial_one, one_mul] at h1
      have h2 : (m - 1).factorial = (m - 1) * (m - 2).factorial := by
        obtain ⟨l, hl⟩ : ∃ l : ℕ, m - 1 = l + 1 := ⟨m - 2, by omega⟩
        rw [hl, Nat.factorial_succ, show m - 2 = l by omega]
      rw [h2] at h1
      have h1' : (Nat.descFactorial (m - 1) (m - 2) : ℝ) = ((m - 1 : ℕ) : ℝ) * F1 := by
        dsimp [F1]; exact_mod_cast h1
      rw [h1', Nat.cast_sub (by omega), Nat.cast_one]
    have hd2 : (Nat.descFactorial k (k - 1) : ℝ) = (k : ℝ) * F2 := by
      have h1 := Nat.factorial_mul_descFactorial (show k - 1 ≤ k by omega)
      rw [show k - (k - 1) = 1 by omega, Nat.factorial_one, one_mul] at h1
      have h2 : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      rw [h2] at h1; dsimp [F2]; exact_mod_cast h1
    rw [hd1, hd2]; ring
  have hCeq : C = (k + 1 : ℝ) * (k : ℝ) / 2 * F1 * F2 * p.coeff (k + 1) := by
    dsimp [C, Q]
    rw [hcoeff_iter, zero_add, hdesc_self, hp2_coeff, if_pos (by omega),
      show m - (m - 2) = 2 by omega]
    dsimp [p1]
    rw [hcoeff_iter, show 2 + (k - 1) = k + 1 by omega]
    have hd2 : (Nat.descFactorial (k + 1) (k - 1) : ℝ) = (k + 1 : ℝ) * (k : ℝ) / 2 * F2 := by
      have h1 := Nat.factorial_mul_descFactorial (show k - 1 ≤ k + 1 by omega)
      rw [show k + 1 - (k - 1) = 2 by omega, Nat.factorial_two] at h1
      have h2 : (k + 1).factorial = (k + 1) * k * (k - 1).factorial := by
        obtain ⟨l, hl⟩ : ∃ l : ℕ, k = l + 1 := ⟨k - 1, by omega⟩
        rw [hl, Nat.factorial_succ, Nat.factorial_succ, Nat.add_sub_cancel]; ring
      rw [h2] at h1
      have h1' : (2 : ℝ) * (Nat.descFactorial (k + 1) (k - 1) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (k : ℝ) * F2 := by
        dsimp [F2]; exact_mod_cast h1
      push_cast at h1'
      linarith
    rw [hd2]; dsimp [F1]; ring
  rw [hAeq, hBeq, hCeq] at hdisc
  have hm_eq : (m : ℝ) = (d - k + 1 : ℝ) := by
    have : m = d - k + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
  have hm1_eq : (m : ℝ) - 1 = (d - k : ℝ) := by linarith
  rw [hm1_eq, hm_eq] at hdisc
  have hfac_pos : 0 < (d - k : ℝ) * (k : ℝ) * F1 ^ 2 * F2 ^ 2 := by
    have hdk : (0 : ℝ) < (d : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (d : ℝ) := by exact_mod_cast (show k < d by omega)
      linarith
    have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    positivity
  have hrew : (d - k : ℝ) * (k : ℝ) * F1 ^ 2 * F2 ^ 2 *
      ((d - k + 1 : ℝ) * (k + 1 : ℝ) * p.coeff (k - 1) * p.coeff (k + 1)) <
      (d - k : ℝ) * (k : ℝ) * F1 ^ 2 * F2 ^ 2 *
        ((d - k : ℝ) * (k : ℝ) * (p.coeff k) ^ 2) := by
    linarith
  exact lt_of_mul_lt_mul_left hrew (le_of_lt hfac_pos)

/-- **Newton's strict ultra-log-concavity** for every row of OEIS A163940: for all `1 ≤ k` with
`k + 1 < n`, `T(n, k - 1) T(n, k + 1) C(n - 1, k)^2 < T(n, k)^2 C(n - 1, k - 1) C(n - 1, k + 1)`. -/
theorem T_newton_ultra_log_concave {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < n) :
    T n (k - 1) * T n (k + 1) * (Nat.choose (n - 1) k) ^ 2 <
      (T n k) ^ 2 * Nat.choose (n - 1) (k - 1) * Nat.choose (n - 1) (k + 1) := by
  set d := n - 1
  have hkd : k + 1 ≤ d := by omega
  obtain ⟨r, hr⟩ := rowPoly_ordered_neg_roots (n := n) (by omega)
  have hnod := (isOrderedNegRoots_factor hr (rowPoly_real_leadingCoeff_pos (by omega))).1
  have hc0 : 0 < (Polynomial.map (Int.castRingHom ℝ) (rowPoly n)).coeff 0 := by
    rw [Polynomial.coeff_map, coeff_rowPoly, T_boundary_and_pos.1 n]; simp
  have hulc := poly_newton_ulc hnod hr.2.2.1 hc0 hk1 hkd
  simp only [Polynomial.coeff_map, coeff_rowPoly, eq_intCast, Int.cast_natCast] at hulc
  have hc1 : (Nat.choose d k : ℝ) * (k : ℝ) = (Nat.choose d (k - 1) : ℝ) * (d - k + 1 : ℝ) := by
    have h := Nat.choose_succ_right_eq d (k - 1)
    rw [show k - 1 + 1 = k by omega, show d - (k - 1) = d - k + 1 by omega] at h
    have h' : (Nat.choose d k : ℝ) * (k : ℝ) =
        (Nat.choose d (k - 1) : ℝ) * ((d - k + 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [h', Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
  have hc2 : (Nat.choose d k : ℝ) * (d - k : ℝ) = (Nat.choose d (k + 1) : ℝ) * (k + 1 : ℝ) := by
    have h := (Nat.choose_succ_right_eq d k).symm
    have h' : (Nat.choose d k : ℝ) * ((d - k : ℕ) : ℝ) =
        (Nat.choose d (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h'
    exact h'
  have hpos1 : 0 < (Nat.choose d (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k - 1 ≤ d by omega)
  have hpos2 : 0 < (Nat.choose d (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkd
  have hpos3 : (0 : ℝ) < (d - k + 1 : ℝ) * (k + 1 : ℝ) := by
    have : (k : ℝ) < (d : ℝ) := by exact_mod_cast (show k < d by omega)
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    positivity
  have hmul := mul_lt_mul_of_pos_left hulc (mul_pos hpos1 hpos2)
  have hreal : ((T n (k - 1) : ℝ) * (T n (k + 1) : ℝ) * (Nat.choose d k : ℝ) ^ 2) *
      ((d - k + 1 : ℝ) * (k + 1 : ℝ)) <
      (((T n k : ℝ) ^ 2 * (Nat.choose d (k - 1) : ℝ) * (Nat.choose d (k + 1) : ℝ))) *
        ((d - k + 1 : ℝ) * (k + 1 : ℝ)) := by
    have hlhs : ((T n (k - 1) : ℝ) * (T n (k + 1) : ℝ) * (Nat.choose d k : ℝ) ^ 2) *
        ((d - k + 1 : ℝ) * (k + 1 : ℝ)) * ((d - k : ℝ) * (k : ℝ)) =
        ((Nat.choose d k : ℝ) * (k : ℝ)) * ((Nat.choose d k : ℝ) * (d - k : ℝ)) *
          ((d - k + 1 : ℝ) * (k + 1 : ℝ) * (T n (k - 1) : ℝ) * (T n (k + 1) : ℝ)) := by ring
    rw [hc1, hc2] at hlhs
    have hdk : (0 : ℝ) < (d - k : ℝ) * (k : ℝ) := by
      have : (k : ℝ) < (d : ℝ) := by exact_mod_cast (show k < d by omega)
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      positivity
    refine lt_of_mul_lt_mul_right ?_ (le_of_lt hdk)
    rw [hlhs]
    calc
      ((Nat.choose d (k - 1) : ℝ) * (d - k + 1 : ℝ)) *
          ((Nat.choose d (k + 1) : ℝ) * (k + 1 : ℝ)) *
          ((d - k + 1 : ℝ) * (k + 1 : ℝ) * (T n (k - 1) : ℝ) * (T n (k + 1) : ℝ)) =
        ((d - k + 1 : ℝ) * (k + 1 : ℝ)) *
          ((Nat.choose d (k - 1) : ℝ) * (Nat.choose d (k + 1) : ℝ) *
            ((d - k + 1 : ℝ) * (k + 1 : ℝ) * (T n (k - 1) : ℝ) * (T n (k + 1) : ℝ))) := by ring
      _ < ((d - k + 1 : ℝ) * (k + 1 : ℝ)) *
          ((Nat.choose d (k - 1) : ℝ) * (Nat.choose d (k + 1) : ℝ) *
            ((d - k : ℝ) * (k : ℝ) * (T n k : ℝ) ^ 2)) :=
        mul_lt_mul_of_pos_left hmul hpos3
      _ = ((T n k : ℝ) ^ 2 * (Nat.choose d (k - 1) : ℝ) * (Nat.choose d (k + 1) : ℝ)) *
          ((d - k + 1 : ℝ) * (k + 1 : ℝ)) * ((d - k : ℝ) * (k : ℝ)) := by ring
  have hfin := lt_of_mul_lt_mul_right hreal (le_of_lt hpos3)
  exact_mod_cast hfin

/-- Strict log-concavity and unimodality of every row `(T(n, 0), ..., T(n, n))` (`n ≥ 1`) of
OEIS A163940. -/
theorem T_strict_log_concave_and_unimodal {n : ℕ} (hn : 1 ≤ n) :
    (∀ k : ℕ, 1 ≤ k → k + 1 < n → T n (k - 1) * T n (k + 1) < (T n k) ^ 2) ∧
      ∃ m : ℕ, m < n ∧
        (∀ i j : ℕ, i ≤ j → j ≤ m → T n i ≤ T n j) ∧
        (∀ i j : ℕ, m ≤ i → i ≤ j → j ≤ n → T n j ≤ T n i) := by
  have hslc : ∀ k : ℕ, 1 ≤ k → k + 1 < n → T n (k - 1) * T n (k + 1) < (T n k) ^ 2 := by
    intro k hk1 hk2
    have hulc := T_newton_ultra_log_concave hk1 hk2
    set d := n - 1
    have hbin : Nat.choose d (k - 1) * Nat.choose d (k + 1) < (Nat.choose d k) ^ 2 := by
      have h1 := Nat.choose_succ_right_eq d (k - 1)
      rw [show k - 1 + 1 = k by omega, show d - (k - 1) = d - k + 1 by omega] at h1
      have h2 := Nat.choose_succ_right_eq d k
      have hlt : Nat.choose d (k - 1) * Nat.choose d (k + 1) * ((d - k + 1) * (k + 1)) <
          (Nat.choose d k) ^ 2 * ((d - k + 1) * (k + 1)) := by
        have heq : Nat.choose d (k - 1) * Nat.choose d (k + 1) * ((d - k + 1) * (k + 1)) =
            (Nat.choose d (k - 1) * (d - k + 1)) * (Nat.choose d (k + 1) * (k + 1)) := by ring
        rw [heq, ← h1, h2]
        have hstep : (Nat.choose d k * k) * (Nat.choose d k * (d - k)) =
            (Nat.choose d k) ^ 2 * (k * (d - k)) := by ring
        rw [hstep]
        refine Nat.mul_lt_mul_of_pos_left ?_ (pow_pos (Nat.choose_pos (by omega)) 2)
        have : k * (d - k) < (k + 1) * (d - k + 1) := by nlinarith [show k < d by omega]
        linarith
      exact lt_of_mul_lt_mul_right hlt (Nat.zero_le _)
    have hpos : 0 < (Nat.choose d k) ^ 2 := pow_pos (Nat.choose_pos (by omega)) 2
    have hchain : T n (k - 1) * T n (k + 1) * (Nat.choose d k) ^ 2 <
        (T n k) ^ 2 * (Nat.choose d k) ^ 2 :=
      lt_of_lt_of_le hulc (by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (le_of_lt hbin))
    exact lt_of_mul_lt_mul_right hchain (Nat.zero_le _)
  refine ⟨hslc, ?_⟩
  let S := (Finset.range n).filter (fun k => ∀ j : ℕ, j < n → T n j ≤ T n k)
  have hSne : S.Nonempty := by
    obtain ⟨m, hm, hmax⟩ :=
      Finset.exists_max_image (Finset.range n) (T n) (Finset.nonempty_range_iff.mpr (by omega))
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, fun j hj => hmax j (Finset.mem_range.mpr hj)⟩⟩
  obtain ⟨m, hmS⟩ := hSne
  have hmn : m < n := Finset.mem_range.mp (Finset.mem_filter.mp hmS).1
  have hstep_up : ∀ j : ℕ, j < m → T n j ≤ T n (j + 1) := by
    intro j hjm
    by_contra hgt
    have hdown : ∀ l : ℕ, j ≤ l → l + 1 < n → T n (l + 1) < T n l := by
      intro l hjl hln
      obtain ⟨t, rfl⟩ : ∃ t : ℕ, l = j + t := ⟨l - j, by omega⟩
      induction t with
      | zero => simp; omega
      | succ t ih =>
        have hprev := ih (by omega) (by omega)
        have hlc := hslc (j + t + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hlc
        have hpos : 0 < T n (j + t + 1) := T_boundary_and_pos.2.2.2.2.2 n (j + t + 1) (by omega)
        rw [show j + (t + 1) = j + t + 1 by omega]
        nlinarith
    have hdec : ∀ t : ℕ, j + 1 ≤ t → t < n → T n t < T n j := by
      intro t hjt htn
      obtain ⟨u, rfl⟩ : ∃ u : ℕ, t = j + 1 + u := ⟨t - (j + 1), by omega⟩
      induction u with
      | zero => simpa using hdown j le_rfl (by omega)
      | succ u ih =>
        exact lt_trans (by
          simpa [add_assoc] using hdown (j + 1 + u) (by omega) (by omega))
          (ih (by omega) (by omega))
    have h1 := hdec m (by omega) hmn
    have h2 := (Finset.mem_filter.mp hmS).2 j (by omega)
    omega
  have hstep_dn : ∀ j : ℕ, m ≤ j → j < n → T n (j + 1) ≤ T n j := by
    intro j hmj hjn
    by_cases hj1 : j + 1 < n
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = m + t := ⟨j - m, by omega⟩
      induction t with
      | zero => simpa using (Finset.mem_filter.mp hmS).2 (m + 1) hj1
      | succ t ih =>
        have hprev := ih (by omega) (by omega) (by omega)
        have hlc := hslc (m + t + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hlc
        have hpos : 0 < T n (m + t + 1) := T_boundary_and_pos.2.2.2.2.2 n (m + t + 1) (by omega)
        rw [show m + (t + 1) = m + t + 1 by omega]
        nlinarith
    · have : j + 1 = n := by omega
      rw [this, T_boundary_and_pos.2.1 n hn]
      exact Nat.zero_le _
  refine ⟨m, hmn, ?_, ?_⟩
  · intro i j hij hjm
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = i + t := ⟨j - i, by omega⟩
    induction t with
    | zero => simp
    | succ t ih =>
      exact le_trans (ih (by omega) (by omega)) (by
        simpa [add_assoc] using hstep_up (i + t) (by omega))
  · intro i j hmi hij hjn
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = i + t := ⟨j - i, by omega⟩
    induction t with
    | zero => simp
    | succ t ih =>
      exact le_trans (by simpa [add_assoc] using hstep_dn (i + t) (by omega) (by omega))
        (ih (by omega) (by omega))

/-! ## Section 4: Archimedean Laguerre-Cauchy and Meijer Borel-Euler-Gompertz identities -/

/-- The Borel-regularized Euler-Gompertz function
`F(x) = ∫_{t > 0} x exp(-t) / (1 + x t) dt = exp(1/x) E_1(1/x)` for `x > 0`. -/
noncomputable def eulerGompertzFn (x : ℝ) : ℝ :=
  ∫ t : ℝ in Set.Ioi 0, x * Real.exp (-t) / (1 + x * t)

/-- Gompertz's constant `δ = ∫_{t > 0} exp(-t) / (1 + t) dt = 0.5963473623...` (OEIS A073003). -/
noncomputable def gompertzConst : ℝ :=
  ∫ t : ℝ in Set.Ioi 0, Real.exp (-t) / (1 + t)

/-- Iterated Euler differential operator `(x d/dx)^m` acting on `f : ℝ → ℝ`. -/
noncomputable def thetaIter : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | m + 1, f, x => x * deriv (thetaIter m f) x

private theorem integrableOn_exp_neg_mul_pow (m : ℕ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ m) (Set.Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  rw [Set.mem_Ioi] at ht
  dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast]

private theorem integral_exp_neg_mul_pow (m : ℕ) :
    (∫ t : ℝ in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ m) = (Nat.factorial m : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial m,
    Real.Gamma_eq_integral (show (0 : ℝ) < (m : ℝ) + 1 by positivity)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [Set.mem_Ioi] at ht
  rw [add_sub_cancel_right, Real.rpow_natCast]

private theorem integrableOn_exp_neg_div (c : ℝ) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => c * (Real.exp (-t) * t ^ m) / (1 + x * t)) (Set.Ioi 0) := by
  have hdom : MeasureTheory.IntegrableOn
      (fun t : ℝ => |c| * (Real.exp (-t) * t ^ m)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_pow m).const_mul |c|
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => c * (Real.exp (-t) * t ^ m) / (1 + x * t))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.div
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg |>.mul
        (continuous_pow m))).continuousOn
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn ?_
    intro t ht; rw [Set.mem_Ioi] at ht; linarith [mul_pos hx ht]
  refine hdom.mono' hmeas ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun t ht => ?_
  rw [Set.mem_Ioi] at ht
  have hden : 1 ≤ 1 + x * t := by linarith [mul_pos hx ht]
  have hnn : 0 ≤ Real.exp (-t) * t ^ m := mul_nonneg (Real.exp_nonneg _) (pow_nonneg ht.le m)
  have hdpos : 0 < 1 + x * t := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hnn, abs_of_pos hdpos]
  exact div_le_self (mul_nonneg (abs_nonneg c) hnn) hden

/-- Exact Laguerre-Cauchy integral representation of the reversed OEIS A163940 polynomials:
`Q_n(y) = ∫_{t > 0} exp(-t) (B_{n + 1}(y) - B_{n + 1}(-t)) / (y + t) dt` for all `n ≥ 0, y ∈ ℝ`. -/
theorem revRowPoly_laguerre_cauchy_integral (n : ℕ) (y : ℝ) :
    Polynomial.aeval y (revRowPoly n) =
      ∫ t : ℝ in Set.Ioi (0 : ℝ),
        Real.exp (-t) *
          ((Polynomial.aeval y (touchardPoly (n + 1)) -
              Polynomial.aeval (-t) (touchardPoly (n + 1))) / (y + t)) := by
  set K : ℝ → ℝ := fun t =>
    ∑ r ∈ Finset.Icc 1 (n + 1),
      (Nat.stirlingSecond (n + 1) r : ℝ) *
        ∑ j ∈ Finset.range r, y ^ (r - 1 - j) * (-1 : ℝ) ^ j * (Real.exp (-t) * t ^ j)
  have hquot : ∀ r : ℕ, 1 ≤ r → ∀ t : ℝ,
      y ^ r - (-t) ^ r = (y + t) * ∑ j ∈ Finset.range r, y ^ (r - 1 - j) * (-t) ^ j := by
    intro r hr t
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
    clear hr
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, show m + 1 + 1 - 1 - (m + 1) = 0 by omega, pow_zero, one_mul,
        mul_add]
      have hsub : ∑ j ∈ Finset.range (m + 1), y ^ (m + 1 + 1 - 1 - j) * (-t) ^ j =
          y * ∑ j ∈ Finset.range (m + 1), y ^ (m + 1 - 1 - j) * (-t) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        rw [show m + 1 + 1 - 1 - j = (m + 1 - 1 - j) + 1 by omega, pow_succ]
        ring
      rw [hsub, ← mul_assoc, mul_comm (y + t) y, mul_assoc, ← ih]
      ring
  have hae : (fun t : ℝ =>
      Real.exp (-t) *
        ((Polynomial.aeval y (touchardPoly (n + 1)) -
            Polynomial.aeval (-t) (touchardPoly (n + 1))) / (y + t))) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))] K := by
    have hne : ∀ᵐ t : ℝ ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)), t ≠ -y := by
      refine MeasureTheory.ae_restrict_of_ae ?_
      rw [MeasureTheory.ae_iff]
      have : {t : ℝ | ¬ t ≠ -y} = {-y} := by ext t; simp
      rw [this, Real.volume_singleton]
    refine hne.mono fun t ht => ?_
    have hyt : y + t ≠ 0 := fun h => ht (by linarith)
    have hdiff : Polynomial.aeval y (touchardPoly (n + 1)) -
        Polynomial.aeval (-t) (touchardPoly (n + 1)) =
        (y + t) * ∑ r ∈ Finset.Icc 1 (n + 1), (Nat.stirlingSecond (n + 1) r : ℝ) *
          ∑ j ∈ Finset.range r, y ^ (r - 1 - j) * (-t) ^ j := by
      have hty : ∀ z : ℝ, Polynomial.aeval z (touchardPoly (n + 1)) =
          ∑ r ∈ Finset.range (n + 2), (Nat.stirlingSecond (n + 1) r : ℝ) * z ^ r := fun z => by
        rw [touchardPoly, map_sum]; refine Finset.sum_congr rfl fun r _ => by simp
      rw [hty y, hty (-t), ← Finset.sum_sub_distrib, Finset.sum_range_succ' _ (n + 1)]
      simp only [pow_zero, mul_one, sub_self, add_zero, Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i1 _ i2 _ h; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        rw [← mul_sub, hquot (i + 1) (by omega) t, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    change Real.exp (-t) * ((Polynomial.aeval y (touchardPoly (n + 1)) -
        Polynomial.aeval (-t) (touchardPoly (n + 1))) / (y + t)) = K t
    rw [hdiff, mul_div_cancel_left₀ _ hyt]
    dsimp [K]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (-t) ^ j = (-1 : ℝ) ^ j * t ^ j := by rw [← mul_pow]; ring
    rw [this]; ring
  rw [MeasureTheory.integral_congr_ae hae]
  have hint_inner : ∀ r j : ℕ,
      MeasureTheory.IntegrableOn
        (fun t : ℝ => y ^ (r - 1 - j) * (-1 : ℝ) ^ j * (Real.exp (-t) * t ^ j)) (Set.Ioi 0) :=
    fun r j => (integrableOn_exp_neg_mul_pow j).const_mul _
  have hint_outer : ∀ r ∈ Finset.Icc 1 (n + 1),
      MeasureTheory.IntegrableOn
        (fun t : ℝ => (Nat.stirlingSecond (n + 1) r : ℝ) *
          ∑ j ∈ Finset.range r, y ^ (r - 1 - j) * (-1 : ℝ) ^ j * (Real.exp (-t) * t ^ j))
        (Set.Ioi 0) := fun r _ =>
    (MeasureTheory.integrable_finsetSum _ fun j _ => hint_inner r j).const_mul _
  dsimp [K]
  rw [MeasureTheory.integral_finsetSum _ hint_outer]
  have heval : ∀ r ∈ Finset.Icc 1 (n + 1),
      (∫ t : ℝ in Set.Ioi (0 : ℝ), (Nat.stirlingSecond (n + 1) r : ℝ) *
        ∑ j ∈ Finset.range r, y ^ (r - 1 - j) * (-1 : ℝ) ^ j * (Real.exp (-t) * t ^ j)) =
      ∑ m ∈ Finset.range (n + 1),
        (if m + 1 ≤ r then
          (-1 : ℝ) ^ (r - 1 - m) * (Nat.factorial (r - 1 - m) : ℝ) *
            (Nat.stirlingSecond (n + 1) r : ℝ) else 0) * y ^ m := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun j _ => hint_inner r j]
    have hj : ∀ j ∈ Finset.range r,
        (∫ t : ℝ in Set.Ioi (0 : ℝ),
          y ^ (r - 1 - j) * (-1 : ℝ) ^ j * (Real.exp (-t) * t ^ j)) =
        y ^ (r - 1 - j) * (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) := fun j _ => by
      rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_pow]
    rw [Finset.sum_congr rfl hj, Finset.mul_sum,
      ← Finset.sum_range_reflect
        (fun j => (Nat.stirlingSecond (n + 1) r : ℝ) *
          (y ^ (r - 1 - j) * (-1 : ℝ) ^ j * (Nat.factorial j : ℝ))) r]
    refine (Finset.sum_congr rfl fun m hm => ?_).trans
      (Finset.sum_subset (fun m hm => by rw [Finset.mem_range] at hm ⊢; omega) fun m _ hnot => ?_)
    · have hmr : m < r := Finset.mem_range.mp hm
      rw [if_pos (by omega), show r - 1 - (r - 1 - m) = m by omega]; ring
    · rw [Finset.mem_range] at hnot; rw [if_neg (by omega), zero_mul]
  rw [Finset.sum_congr rfl heval, Finset.sum_comm]
  have hrev_ev : Polynomial.aeval y (revRowPoly n) =
      ∑ m ∈ Finset.range (n + 1), (revT n m : ℝ) * y ^ m := by
    rw [revRowPoly, map_sum]; refine Finset.sum_congr rfl fun m _ => by simp
  rw [hrev_ev]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := by rw [Finset.mem_range] at hm; omega
  rw [← Finset.sum_mul]
  refine congr_arg (· * y ^ m) ?_
  have hsh := T_eq_shifted_stirling_sum (n := n) (k := n - m) (by omega)
  unfold T at hsh
  rw [if_pos (by omega), show n - (n - m) = m by omega] at hsh
  have hsh' : (revT n m : ℝ) = ∑ j ∈ Finset.range (n - m + 1),
      (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) * (Nat.stirlingSecond (n + 1) (m + 1 + j) : ℝ) := by
    have : ∀ j : ℕ, n + 1 + j - (n - m) = m + 1 + j := fun j => by omega
    simp_rw [this] at hsh
    exact_mod_cast hsh
  rw [hsh']
  refine (Finset.sum_bij (t := Finset.Icc (m + 1) (n + 1))
      (fun j _ => m + 1 + j) ?_ ?_ ?_ ?_).trans
    (Finset.sum_subset (fun r hr => by rw [Finset.mem_Icc] at hr ⊢; omega) fun r hr hnot => ?_)
  · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j1 _ j2 _ h; omega
  · intro r hr; rw [Finset.mem_Icc] at hr
    exact ⟨r - (m + 1), Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _; rw [if_pos (by omega), show m + 1 + j - 1 - m = j by omega]
  · rw [Finset.mem_Icc] at hr hnot; rw [if_neg (by omega)]

private theorem integrableOn_borel_touchard (n : ℕ) {x : ℝ} (hx : 0 < x) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.exp (-t) * Polynomial.aeval (-t) (touchardPoly (n + 1)) / (1 + x * t))
      (Set.Ioi 0) := by
  have heq : (fun t : ℝ =>
      Real.exp (-t) * Polynomial.aeval (-t) (touchardPoly (n + 1)) / (1 + x * t)) =
      fun t : ℝ => ∑ r ∈ Finset.range (n + 2),
        ((Nat.stirlingSecond (n + 1) r : ℝ) * (-1 : ℝ) ^ r) *
          (Real.exp (-t) * t ^ r) / (1 + x * t) := by
    ext t
    have hbt : Polynomial.aeval (-t) (touchardPoly (n + 1)) =
        ∑ r ∈ Finset.range (n + 2), (Nat.stirlingSecond (n + 1) r : ℝ) * (-t) ^ r := by
      rw [touchardPoly, map_sum]; refine Finset.sum_congr rfl fun r _ => by simp
    rw [hbt, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : (-t) ^ r = (-1 : ℝ) ^ r * t ^ r := by rw [← mul_pow]; ring
    rw [this]; ring
  rw [heq]
  exact MeasureTheory.integrable_finsetSum _ fun r _ => integrableOn_exp_neg_div _ r hx

/-- **Meijer's Borel-Euler-Gompertz integral identity** (OEIS A163940, Aug. 13, 2009): for all
`n ≥ 0` and all `x > 0`,
`x R_n(x) - ST_n(x) F(x) = -x^(n + 2) ∫_{t > 0} exp(-t) B_{n + 1}(-t) / (1 + x t) dt`. -/
theorem meijer_borel_euler_gompertz_identity (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x * Polynomial.aeval x (rowPoly n) -
        Polynomial.aeval x (recipStirlingPoly (n + 1)) * eulerGompertzFn x =
      -x ^ (n + 2) * ∫ t : ℝ in Set.Ioi (0 : ℝ),
        Real.exp (-t) * Polynomial.aeval (-t) (touchardPoly (n + 1)) / (1 + x * t) := by
  have hxnz : x ≠ 0 := ne_of_gt hx
  have hlc := revRowPoly_laguerre_cauchy_integral n x⁻¹
  set b := Polynomial.aeval x⁻¹ (touchardPoly (n + 1))
  have hsplit : ∀ t ∈ Set.Ioi (0 : ℝ),
      Real.exp (-t) * ((b - Polynomial.aeval (-t) (touchardPoly (n + 1))) / (x⁻¹ + t)) =
        b * (x * Real.exp (-t) / (1 + x * t)) -
          x * (Real.exp (-t) * Polynomial.aeval (-t) (touchardPoly (n + 1)) / (1 + x * t)) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have hden : 1 + x * t ≠ 0 := ne_of_gt (by linarith [mul_pos hx ht])
    have hxinv : x⁻¹ + t = (1 + x * t) / x := by field_simp [hxnz]
    rw [hxinv]
    field_simp [hxnz, hden]
  have hint1 : MeasureTheory.IntegrableOn
      (fun t : ℝ => x * Real.exp (-t) / (1 + x * t)) (Set.Ioi 0) := by
    simpa using integrableOn_exp_neg_div x 0 hx
  have hint2 := integrableOn_borel_touchard n hx
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hsplit,
    MeasureTheory.integral_sub (hint1.const_mul b) (hint2.const_mul x),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hlc
  change Polynomial.aeval x⁻¹ (revRowPoly n) = b * eulerGompertzFn x - x * _ at hlc
  have hrev : x ^ (n + 1) * Polynomial.aeval x⁻¹ (revRowPoly n) =
      x * Polynomial.aeval x (rowPoly n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [revRowPoly, rowPoly, T, revT]
    · rw [pow_succ', mul_assoc]
      have h1 := rowPoly_eval_eq_rev hn hxnz
      obtain ⟨_, _, _, hmul⟩ := revRowPoly_div_X_nodal hn
      have h2 : Polynomial.aeval x⁻¹ (revRowPoly n) = x⁻¹ * (pascalPencil 0 n n).eval x⁻¹ := by
        have hmap : Polynomial.aeval x⁻¹ (revRowPoly n) =
            (Polynomial.map (Int.castRingHom ℝ) (revRowPoly n)).eval x⁻¹ := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; rfl
        rw [hmap, hmul, Polynomial.eval_mul, Polynomial.eval_X]
      rw [h1, h2]
      have hxp : x ^ n * (x⁻¹ * (pascalPencil 0 n n).eval x⁻¹) =
          x ^ (n - 1) * (pascalPencil 0 n n).eval x⁻¹ := by
        have h1' : x ^ n * x⁻¹ = x ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_add, pow_one]
          rw [mul_assoc, mul_inv_cancel₀ hxnz, mul_one]
        linear_combination (pascalPencil 0 n n).eval x⁻¹ * h1'
      rw [hxp]
  have hst : x ^ (n + 1) * b = Polynomial.aeval x (recipStirlingPoly (n + 1)) := by
    dsimp [b]
    have hbt : Polynomial.aeval x⁻¹ (touchardPoly (n + 1)) =
        ∑ r ∈ Finset.range (n + 2), (Nat.stirlingSecond (n + 1) r : ℝ) * (x⁻¹) ^ r := by
      rw [touchardPoly, map_sum]; refine Finset.sum_congr rfl fun r _ => by simp
    have hsr : Polynomial.aeval x (recipStirlingPoly (n + 1)) =
        ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond (n + 1) (n + 1 - k) : ℝ) * x ^ k := by
      rw [recipStirlingPoly, map_sum]; refine Finset.sum_congr rfl fun k _ => by simp
    rw [hbt, hsr, Finset.mul_sum, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rw [← Finset.sum_range_reflect
      (fun k => (Nat.stirlingSecond (n + 1) (n + 1 - k) : ℝ) * x ^ k) (n + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n + 1 := Finset.mem_range.mp hj
    have hpow : x ^ (n + 1) * (x⁻¹) ^ (j + 1) = x ^ (n + 1 - 1 - j) := by
      conv_lhs => rw [show n + 1 = (n + 1 - 1 - j) + (j + 1) by omega]
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hxnz, one_pow, mul_one]
    rw [show n + 1 - (n + 1 - 1 - j) = j + 1 by omega]
    linear_combination (Nat.stirlingSecond (n + 1) (j + 1) : ℝ) * hpow
  have hmul := congr_arg (x ^ (n + 1) * ·) hlc
  rw [hrev, mul_sub, ← mul_assoc, hst, ← mul_assoc, ← pow_succ] at hmul
  linarith

private theorem hasDerivAt_eulerGompertzFn {x0 : ℝ} (hx0 : 0 < x0) :
    HasDerivAt eulerGompertzFn ((1 - eulerGompertzFn x0 / x0) / x0) x0 := by
  have hs : Set.Icc (x0 / 2) (2 * x0) ∈ nhds x0 :=
    Icc_mem_nhds (by linarith) (by linarith)
  set F : ℝ → ℝ → ℝ := fun x t => x * Real.exp (-t) / (1 + x * t)
  set F' : ℝ → ℝ → ℝ := fun x t => Real.exp (-t) / (1 + x * t) ^ 2
  have hF_meas : ∀ᶠ x in nhds x0,
      MeasureTheory.AEStronglyMeasurable (F x) (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    refine Filter.eventually_of_mem hs fun x hx => ?_
    have hxp : 0 < x := by linarith [hx.1]
    exact (integrableOn_exp_neg_div x 0 hxp |> fun h => by simpa [F] using h.aestronglyMeasurable)
  have hF_int : MeasureTheory.Integrable (F x0) (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    have h0 := integrableOn_exp_neg_div x0 0 hx0
    simp only [pow_zero, mul_one] at h0; exact h0
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' x0)
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn
      ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousOn ?_
    intro t ht; rw [Set.mem_Ioi] at ht
    exact pow_ne_zero 2 (ne_of_gt (by linarith [mul_pos hx0 ht]))
  have h_bound : ∀ᵐ t : ℝ ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      ∀ x ∈ Set.Icc (x0 / 2) (2 * x0), ‖F' x t‖ ≤ Real.exp (-t) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t ht x hx => ?_
    rw [Set.mem_Ioi] at ht
    have hxp : 0 < x := by linarith [hx.1]
    have hden : 1 ≤ (1 + x * t) ^ 2 := by nlinarith [mul_pos hxp ht]
    dsimp [F']
    have hdp : 0 < (1 + x * t) ^ 2 := by linarith
    change |Real.exp (-t) / (1 + x * t) ^ 2| ≤ Real.exp (-t)
    rw [abs_of_pos (div_pos (Real.exp_pos _) hdp)]
    exact div_le_self (Real.exp_nonneg _) hden
  have hb_int : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-t))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    have h0 := integrableOn_exp_neg_mul_pow 0
    simp only [pow_zero, mul_one] at h0; exact h0
  have h_diff : ∀ᵐ t : ℝ ∂MeasureTheory.volume.restrict (Set.Ioi 0),
      ∀ x ∈ Set.Icc (x0 / 2) (2 * x0), HasDerivAt (F · t) (F' x t) x := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t ht x hx => ?_
    rw [Set.mem_Ioi] at ht
    have hxp : 0 < x := by linarith [hx.1]
    have hden : 1 + x * t ≠ 0 := ne_of_gt (by linarith [mul_pos hxp ht])
    have hn : HasDerivAt (fun u : ℝ => u * Real.exp (-t)) (1 * Real.exp (-t)) x :=
      (hasDerivAt_id x).mul_const _
    have hd : HasDerivAt (fun u : ℝ => 1 + u * t) (1 * t) x :=
      ((hasDerivAt_id x).mul_const t).const_add 1
    exact (hn.div hd hden).congr_deriv (by simp only [F']; ring)
  obtain ⟨hF'_int, hderiv⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound hb_int
      h_diff
  change HasDerivAt eulerGompertzFn (∫ t : ℝ in Set.Ioi 0, F' x0 t) x0 at hderiv
  set g : ℝ → ℝ := fun t => -Real.exp (-t) / (1 + x0 * t)
  set g' : ℝ → ℝ := fun t => Real.exp (-t) / (1 + x0 * t) + x0 * F' x0 t
  have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.mem_Ici] at ht
    have hden : 1 + x0 * t ≠ 0 := ne_of_gt (by linarith [mul_nonneg hx0.le ht])
    have hn : HasDerivAt (fun u : ℝ => -Real.exp (-u)) (-(Real.exp (-t) * (-1))) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).neg
    have hd : HasDerivAt (fun u : ℝ => 1 + x0 * u) (x0 * 1) t :=
      ((hasDerivAt_id t).const_mul x0).const_add 1
    exact (hn.div hd hden).congr_deriv (by simp only [g', F']; field_simp [hden]; ring)
  have hg_tend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨0, fun t ht => ?_⟩)
      (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot)
    dsimp [g]
    have hden : 1 ≤ 1 + x0 * t := by linarith [mul_nonneg hx0.le ht]
    have hdpos : 0 < 1 + x0 * t := by linarith
    change |-Real.exp (-t) / (1 + x0 * t)| ≤ Real.exp (-t)
    rw [abs_div, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hdpos]
    exact div_le_self (Real.exp_nonneg _) hden
  have h1int : MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.exp (-t) / (1 + x0 * t)) (Set.Ioi 0) := by
    simpa using integrableOn_exp_neg_div 1 0 hx0
  have hg'_int : MeasureTheory.IntegrableOn g' (Set.Ioi 0) :=
    h1int.add (hF'_int.const_mul x0)
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hg_deriv hg'_int hg_tend
  have hg0 : 0 - g 0 = 1 := by simp [g]
  rw [hg0] at hibp
  rw [MeasureTheory.integral_add h1int (hF'_int.const_mul x0),
    MeasureTheory.integral_const_mul] at hibp
  have heq_eg : eulerGompertzFn x0 / x0 =
      ∫ t : ℝ in Set.Ioi (0 : ℝ), Real.exp (-t) / (1 + x0 * t) := by
    unfold eulerGompertzFn
    have : (fun t : ℝ => x0 * Real.exp (-t) / (1 + x0 * t)) =
        fun t : ℝ => x0 * (Real.exp (-t) / (1 + x0 * t)) := by ext t; ring
    rw [this, MeasureTheory.integral_const_mul, mul_div_cancel_left₀ _ (ne_of_gt hx0)]
  have hval : (∫ t : ℝ in Set.Ioi (0 : ℝ), F' x0 t) = (1 - eulerGompertzFn x0 / x0) / x0 := by
    rw [heq_eg, eq_div_iff (ne_of_gt hx0)]; linarith [hibp]
  rwa [hval] at hderiv

private theorem recipStirlingPoly_diff_recurrence (n : ℕ) :
    recipStirlingPoly (n + 2) =
      Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.X * recipStirlingPoly (n + 1) -
        Polynomial.X ^ 2 * Polynomial.derivative (recipStirlingPoly (n + 1)) +
        recipStirlingPoly (n + 1) := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
    coeff_recipStirlingPoly]
  rcases k with _ | k
  · simp [Nat.stirlingSecond_self]
  · rw [Polynomial.coeff_X_mul, coeff_recipStirlingPoly]
    have hx2 : Polynomial.coeff
        (Polynomial.X ^ 2 * Polynomial.derivative (recipStirlingPoly (n + 1))) (k + 1) =
        if k < n + 1 then (k : ℤ) * (Nat.stirlingSecond (n + 1) (n + 1 - k) : ℤ) else 0 := by
      rcases k with _ | k
      · rw [pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]; simp
      · rw [pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
          Polynomial.coeff_derivative, coeff_recipStirlingPoly]
        split_ifs <;> [ (push_cast; ring) ; simp ]
    rw [hx2]
    by_cases hk : k < n + 1
    · rw [if_pos (by omega), if_pos hk, if_pos hk, show n + 2 - (k + 1) = n + 1 - k by omega]
      obtain ⟨r, hr⟩ : ∃ r : ℕ, n + 1 - k = r + 1 := ⟨n - k, by omega⟩
      rw [hr]
      by_cases hk1 : k + 1 < n + 1
      · rw [if_pos hk1, show n + 1 - (k + 1) = r by omega, Nat.stirlingSecond_succ_succ]
        have hr' : (r + 1 : ℤ) = (n + 1 : ℤ) - (k : ℤ) := by omega
        push_cast
        linear_combination (Nat.stirlingSecond (n + 1) (r + 1) : ℤ) * hr'
      · have hkn : k = n := by omega
        subst hkn
        have hr0 : r = 0 := by omega
        subst hr0
        simp [Nat.stirlingSecond_one_right]
    · rw [if_neg (by omega), if_neg hk, if_neg hk, if_neg (by omega)]; ring

/-- **Meijer's iterated Euler-Gompertz differential formula**: for all `n ≥ 0` and all `x > 0`,
`(x d/dx)^(n + 1) F(x) = (-1)^n (x R_n(x) - ST_n(x) F(x)) / x^(n + 1)`. -/
theorem meijer_theta_iter_eulerGompertzFn (n : ℕ) :
    ∀ {x : ℝ}, 0 < x →
      thetaIter (n + 1) eulerGompertzFn x =
        (-1 : ℝ) ^ n *
          (x * Polynomial.aeval x (rowPoly n) -
            Polynomial.aeval x (recipStirlingPoly (n + 1)) * eulerGompertzFn x) /
          x ^ (n + 1) := by
  induction n with
  | zero =>
    intro x hx
    have hr0 : Polynomial.aeval x (rowPoly 0) = 1 := by simp [rowPoly, T, revT]
    have hs1 : Polynomial.aeval x (recipStirlingPoly 1) = 1 := by
      simp [recipStirlingPoly, Nat.stirlingSecond]
    change x * deriv eulerGompertzFn x =
      (-1 : ℝ) ^ 0 * (x * Polynomial.aeval x (rowPoly 0) -
        Polynomial.aeval x (recipStirlingPoly 1) * eulerGompertzFn x) / x ^ 1
    rw [(hasDerivAt_eulerGompertzFn hx).deriv, hr0, hs1]
    have hxnz : x ≠ 0 := ne_of_gt hx
    field_simp [hxnz]
  | succ n ih =>
    intro x hx
    have hxnz : x ≠ 0 := ne_of_gt hx
    set Rn := Polynomial.map (Int.castRingHom ℝ) (rowPoly n)
    set Sn := Polynomial.map (Int.castRingHom ℝ) (recipStirlingPoly (n + 1))
    set g : ℝ → ℝ := fun u =>
      (-1 : ℝ) ^ n * (u * Rn.eval u - Sn.eval u * eulerGompertzFn u) / u ^ (n + 1)
    have hev : thetaIter (n + 1) eulerGompertzFn =ᶠ[nhds x] g := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds hx) fun u hu => ?_
      rw [Set.mem_Ioi] at hu
      rw [ih hu]
      simp [g, Rn, Sn, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hnum : HasDerivAt (fun u : ℝ => u * Rn.eval u - Sn.eval u * eulerGompertzFn u)
        ((1 * Rn.eval x + x * Rn.derivative.eval x) -
          (Sn.derivative.eval x * eulerGompertzFn x +
            Sn.eval x * ((1 - eulerGompertzFn x / x) / x))) x :=
      ((hasDerivAt_id x).mul (Rn.hasDerivAt x)).sub
        ((Sn.hasDerivAt x).mul (hasDerivAt_eulerGompertzFn hx))
    have hgd : HasDerivAt g
        (((-1 : ℝ) ^ n *
            (((1 * Rn.eval x + x * Rn.derivative.eval x) -
              (Sn.derivative.eval x * eulerGompertzFn x +
                Sn.eval x * ((1 - eulerGompertzFn x / x) / x)))) * x ^ (n + 1) -
          (-1 : ℝ) ^ n * (x * Rn.eval x - Sn.eval x * eulerGompertzFn x) *
            (((n + 1 : ℕ) : ℝ) * x ^ n)) / (x ^ (n + 1)) ^ 2) x := by
      exact (hnum.const_mul ((-1 : ℝ) ^ n)).div (hasDerivAt_pow (n + 1) x)
        (pow_ne_zero (n + 1) hxnz)
    change x * deriv (thetaIter (n + 1) eulerGompertzFn) x = _
    rw [hev.deriv_eq, hgd.deriv]
    have hR := congr_arg (Polynomial.aeval x) (rowPoly_meijer_diff_recurrence n)
    have hS := congr_arg (Polynomial.aeval x) (recipStirlingPoly_diff_recurrence n)
    have haeR : Polynomial.aeval x (rowPoly n) = Rn.eval x := by
      simp [Rn, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have haedR : Polynomial.aeval x (Polynomial.derivative (rowPoly n)) = Rn.derivative.eval x := by
      simp [Rn, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map]
    have haeS : Polynomial.aeval x (recipStirlingPoly (n + 1)) = Sn.eval x := by
      simp [Sn, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have haedS : Polynomial.aeval x (Polynomial.derivative (recipStirlingPoly (n + 1))) =
        Sn.derivative.eval x := by
      simp [Sn, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map]
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X,
      map_natCast, haeR, haedR, haeS, haedS] at hR hS
    rw [hR, hS, pow_succ ((-1 : ℝ)) n]
    push_cast
    field_simp [hxnz]
    ring

/-- Specialization of Meijer's Borel-Euler-Gompertz identity at `x = 1`: exact integral formula for
the Gould-Bell linear form `g_n - B_{n + 1} δ` in Gompertz's constant `δ = A073003`. -/
theorem gould_gompertz_bell_identity (n : ℕ) :
    (gould n : ℝ) - (bell (n + 1) : ℝ) * gompertzConst =
      -∫ t : ℝ in Set.Ioi (0 : ℝ),
        Real.exp (-t) * Polynomial.aeval (-t) (touchardPoly (n + 1)) / (1 + t) := by
  have h := meijer_borel_euler_gompertz_identity n one_pos
  have hR : Polynomial.aeval (1 : ℝ) (rowPoly n) = (gould n : ℝ) := by
    simp [rowPoly, gould]
  have hS : Polynomial.aeval (1 : ℝ) (recipStirlingPoly (n + 1)) = (bell (n + 1) : ℝ) := by
    have h1 : Polynomial.aeval (1 : ℝ) (recipStirlingPoly (n + 1)) =
        ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond (n + 1) (n + 1 - k) : ℝ) := by
      rw [recipStirlingPoly, map_sum]; refine Finset.sum_congr rfl fun k _ => by simp
    have h2 : (bell (n + 1) : ℝ) =
        ∑ m ∈ Finset.range (n + 1), (Nat.stirlingSecond (n + 1) (m + 1) : ℝ) := by
      unfold bell; rw [Finset.sum_range_succ' _ (n + 1), Nat.stirlingSecond_succ_zero, add_zero]
      push_cast; rfl
    rw [h1, h2, ← Finset.sum_range_reflect
      (fun k => (Nat.stirlingSecond (n + 1) (n + 1 - k) : ℝ)) (n + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have : m < n + 1 := Finset.mem_range.mp hm
    rw [show n + 1 - (n + 1 - 1 - m) = m + 1 by omega]
  have hF : eulerGompertzFn 1 = gompertzConst := by simp [eulerGompertzFn, gompertzConst]
  simp only [hR, hS, hF, one_mul, one_pow, neg_one_mul] at h
  exact h

/-! ## Section 5: Mod-`p` Euler-Gompertz-Touchard theory and Gould minimal-period dichotomy -/

/-- Truncated `p`-adic Euler-Gompertz polynomial `F_p(X) = ∑_{j = 0}^{p - 1} (-1)^j j! X^j`. -/
noncomputable def padicGompertzPoly (p : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range p, Polynomial.C ((-1 : ℤ) ^ j * (Nat.factorial j : ℤ)) * Polynomial.X ^ j

/-- Alternating factorial sum `δ_p = F_p(1) = ∑_{j = 0}^{p - 1} (-1)^j j!` (cf. OEIS A005165;
primes `p ∣ δ_p` are OEIS A064384: `2, 5, 13, 37, 463, ...`). -/
def altFactSum (p : ℕ) : ℤ :=
  ∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * (Nat.factorial j : ℤ)

/-- Exponential tail `c_p(n) = ∑_{m = 1}^{p - 1} (-1)^(p - m) m^n (p - m)!` of minimal period
`p - 1` modulo `p` governing the Gould and OEIS A163940 Touchard defect. -/
def gouldTail (p n : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc 1 (p - 1), (-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ)

/-- Pure periodicity from `n = 0` of `f : ℕ → ℕ` modulo `p` with positive period `L`. -/
def IsModPeriod (f : ℕ → ℕ) (p L : ℕ) : Prop :=
  1 ≤ L ∧ ∀ n : ℕ, f (n + L) % p = f n % p

/-- Exact minimal modulo-`p` period `L` of `f` (every positive period is divisible by `L`). -/
def IsMinModPeriod (f : ℕ → ℕ) (p L : ℕ) : Prop :=
  IsModPeriod f p L ∧ ∀ M : ℕ, IsModPeriod f p M → L ∣ M

private def PolyCongMod (d : ℤ) (P Q : Polynomial ℤ) : Prop :=
  ∀ k : ℕ, d ∣ Polynomial.coeff (P - Q) k

private theorem padicGompertzPoly_diff_id {p : ℕ} (_ : 1 ≤ p) :
    -Polynomial.X ^ 2 * Polynomial.derivative (padicGompertzPoly p) -
        Polynomial.X * padicGompertzPoly p =
      padicGompertzPoly p - 1 +
        Polynomial.C ((-1 : ℤ) ^ p * (Nat.factorial p : ℤ)) * Polynomial.X ^ p := by
  have hlhs : -Polynomial.X ^ 2 * Polynomial.derivative (padicGompertzPoly p) -
      Polynomial.X * padicGompertzPoly p =
      ∑ j ∈ Finset.range p,
        Polynomial.C ((-1 : ℤ) ^ (j + 1) * (Nat.factorial (j + 1) : ℤ)) *
          Polynomial.X ^ (j + 1) := by
    unfold padicGompertzPoly
    rw [Polynomial.derivative_sum, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.derivative_C_mul]
    rcases j with _ | j
    · simp
    · rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel, Nat.factorial_succ (j + 1),
        pow_succ (-1 : ℤ) (j + 1)]
      push_cast
      simp only [map_mul, map_neg, map_one, map_add, map_natCast]
      ring
  rw [hlhs]
  unfold padicGompertzPoly
  have hrhs : ∑ j ∈ Finset.range (p + 1),
      Polynomial.C ((-1 : ℤ) ^ j * (Nat.factorial j : ℤ)) * Polynomial.X ^ j =
      1 + ∑ j ∈ Finset.range p,
        Polynomial.C ((-1 : ℤ) ^ (j + 1) * (Nat.factorial (j + 1) : ℤ)) *
          Polynomial.X ^ (j + 1) := by
    rw [Finset.sum_range_succ' _ p]; simp [add_comm]
  rw [Finset.sum_range_succ _ p] at hrhs
  linear_combination -hrhs

/-- **Universal modulo-`p` Euler-Gompertz polynomial avatar**: for every prime `p` and every
`n ≥ 0`, `R_n(X) ≡ F_p(X) ST_n(X) - ∑_{m = 1}^{p - 1} (-1)^(p - m) m^n (p - m)! X^(n + p - m)`
modulo `p` in `ℤ[X]` (cf. Dragovich-Misic 2014, eq. (3.4) for the finite-sum precursor at
`N = p`). -/
theorem rowPoly_mod_prime_gompertz {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    ∀ k : ℕ, (p : ℤ) ∣ Polynomial.coeff
      (rowPoly n -
        (padicGompertzPoly p * recipStirlingPoly (n + 1) -
          ∑ m ∈ Finset.Icc 1 (p - 1),
            Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ)) *
              Polynomial.X ^ (n + p - m))) k := by
  induction n with
  | zero =>
    intro k
    have heq : rowPoly 0 =
        padicGompertzPoly p * recipStirlingPoly 1 -
          ∑ m ∈ Finset.Icc 1 (p - 1),
            Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ 0 * (Nat.factorial (p - m) : ℤ)) *
              Polynomial.X ^ (0 + p - m) := by
      have hr0 : rowPoly 0 = 1 := by simp [rowPoly, T, revT]
      have hs0 : recipStirlingPoly 1 = 1 := by simp [recipStirlingPoly, Nat.stirlingSecond]
      rw [hr0, hs0, mul_one]
      unfold padicGompertzPoly
      have hppos := hp.pos
      obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q + 1 := ⟨p - 1, by omega⟩
      rw [Finset.sum_range_succ' _ q]
      simp only [pow_zero, Nat.factorial_zero, mul_one, zero_add, Nat.add_sub_cancel]
      have hbij :
          ∑ j ∈ Finset.range q,
              Polynomial.C ((-1 : ℤ) ^ (j + 1) * (Nat.factorial (j + 1) : ℤ)) *
                Polynomial.X ^ (j + 1) =
            ∑ m ∈ Finset.Icc 1 q,
              Polynomial.C ((-1 : ℤ) ^ (q + 1 - m) * (Nat.factorial (q + 1 - m) : ℤ)) *
                Polynomial.X ^ (q + 1 - m) := by
        refine Finset.sum_bij (fun j _ => q - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j1 hj1 j2 hj2 h; rw [Finset.mem_range] at hj1 hj2; omega
        · intro m hm; rw [Finset.mem_Icc] at hm
          exact ⟨q - m, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_range] at hj
          rw [show q + 1 - (q - j) = j + 1 by omega]
      rw [hbij]; simp only [one_mul]; abel
    rw [heq, sub_self, Polynomial.coeff_zero]; exact dvd_zero _
  | succ n ih =>
    set Gn := padicGompertzPoly p * recipStirlingPoly (n + 1) -
      ∑ m ∈ Finset.Icc 1 (p - 1),
        Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ)) *
          Polynomial.X ^ (n + p - m)
    set Gn1 := padicGompertzPoly p * recipStirlingPoly (n + 2) -
      ∑ m ∈ Finset.Icc 1 (p - 1),
        Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ (n + 1) * (Nat.factorial (p - m) : ℤ)) *
          Polynomial.X ^ (n + 1 + p - m)
    set D := rowPoly n - Gn
    have hstep1 : ∀ k : ℕ, (p : ℤ) ∣ Polynomial.coeff
        (Polynomial.C (n : ℤ) * Polynomial.X * D - Polynomial.X ^ 2 * D.derivative) k := by
      intro k
      rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
      refine dvd_sub ?_ ?_
      · rcases k with _ | k
        · simp
        · rw [Polynomial.coeff_X_mul]; exact dvd_mul_of_dvd_right (ih k) _
      · rcases k with _ | _ | k
        · simp
        · rw [pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]; simp
        · rw [pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
            Polynomial.coeff_derivative]
          exact dvd_mul_of_dvd_left (ih (k + 1)) _
    have hstep2 : Polynomial.C (n : ℤ) * Polynomial.X * Gn - Polynomial.X ^ 2 * Gn.derivative +
        recipStirlingPoly (n + 1) - Gn1 =
        Polynomial.C ((-1 : ℤ) ^ p * (Nat.factorial p : ℤ)) * Polynomial.X ^ p *
            recipStirlingPoly (n + 1) +
          Polynomial.C (p : ℤ) * ∑ m ∈ Finset.Icc 1 (p - 1),
            Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ)) *
              Polynomial.X ^ (n + 1 + p - m) := by
      have hfp := padicGompertzPoly_diff_id hp.one_le
      have hfp' : -Polynomial.X ^ 2 * (padicGompertzPoly p).derivative =
          (Polynomial.X + 1) * padicGompertzPoly p - 1 +
            Polynomial.C ((-1 : ℤ) ^ p * (Nat.factorial p : ℤ)) * Polynomial.X ^ p := by
        linear_combination hfp
      have hst := recipStirlingPoly_diff_recurrence n
      have hmain : Polynomial.C (n : ℤ) * Polynomial.X *
            (padicGompertzPoly p * recipStirlingPoly (n + 1)) -
          Polynomial.X ^ 2 * (padicGompertzPoly p * recipStirlingPoly (n + 1)).derivative +
          recipStirlingPoly (n + 1) - padicGompertzPoly p * recipStirlingPoly (n + 2) =
          Polynomial.C ((-1 : ℤ) ^ p * (Nat.factorial p : ℤ)) * Polynomial.X ^ p *
            recipStirlingPoly (n + 1) := by
        rw [Polynomial.derivative_mul, hst]
        simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
        linear_combination recipStirlingPoly (n + 1) * hfp'
      have hrem :
          -(Polynomial.C (n : ℤ) * Polynomial.X *
              ∑ m ∈ Finset.Icc 1 (p - 1),
                Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ)) *
                  Polynomial.X ^ (n + p - m)) +
            Polynomial.X ^ 2 *
              (∑ m ∈ Finset.Icc 1 (p - 1),
                Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ)) *
                  Polynomial.X ^ (n + p - m)).derivative +
            ∑ m ∈ Finset.Icc 1 (p - 1),
              Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ (n + 1) *
                (Nat.factorial (p - m) : ℤ)) * Polynomial.X ^ (n + 1 + p - m) =
          Polynomial.C (p : ℤ) * ∑ m ∈ Finset.Icc 1 (p - 1),
            Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ)) *
              Polynomial.X ^ (n + 1 + p - m) := by
        rw [map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        have hexp : n + p - m = (n + p - m - 1) + 1 := by omega
        rw [Polynomial.derivative_C_mul, hexp, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
        have h1 : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (n + p - m - 1 + 1) =
            Polynomial.X ^ (n + 1 + p - m) := by
          rw [← pow_succ', show n + p - m - 1 + 1 + 1 = n + 1 + p - m by omega]
        have h2 : (Polynomial.X : Polynomial ℤ) ^ 2 * Polynomial.X ^ (n + p - m - 1) =
            Polynomial.X ^ (n + 1 + p - m) := by
          rw [← pow_add, show 2 + (n + p - m - 1) = n + 1 + p - m by omega]
        have h3 : (Polynomial.C ((n + p - m - 1 + 1 : ℕ) : ℤ) : Polynomial ℤ) =
            Polynomial.C (n : ℤ) + Polynomial.C (p : ℤ) - Polynomial.C (m : ℤ) := by
          rw [← map_add, ← map_sub]; congr 1; omega
        set c0 : Polynomial ℤ :=
          Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ))
        have hc1 : Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ (n + 1) *
            (Nat.factorial (p - m) : ℤ)) = c0 * Polynomial.C (m : ℤ) := by
          dsimp [c0]; rw [← map_mul, pow_succ]; congr 1; ring
        rw [hc1, h3]
        linear_combination (-Polynomial.C (n : ℤ) * c0) * h1 +
          (c0 * (Polynomial.C (n : ℤ) + Polynomial.C (p : ℤ) - Polynomial.C (m : ℤ))) * h2
      dsimp [Gn, Gn1]
      rw [Polynomial.derivative_sub]
      linear_combination hmain + hrem
    intro k
    have hsplit : rowPoly (n + 1) - Gn1 =
        (Polynomial.C (n : ℤ) * Polynomial.X * D - Polynomial.X ^ 2 * D.derivative) +
          (Polynomial.C (n : ℤ) * Polynomial.X * Gn - Polynomial.X ^ 2 * Gn.derivative +
            recipStirlingPoly (n + 1) - Gn1) := by
      rw [rowPoly_meijer_diff_recurrence n]
      dsimp [D]
      rw [Polynomial.derivative_sub]
      ring
    rw [hsplit, Polynomial.coeff_add]
    refine dvd_add (hstep1 k) ?_
    rw [hstep2, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    refine dvd_add ?_ (dvd_mul_right _ _)
    have hpfac : (p : ℤ) ∣ (-1 : ℤ) ^ p * (Nat.factorial p : ℤ) :=
      dvd_mul_of_dvd_right (by exact_mod_cast Nat.dvd_factorial hp.pos le_rfl) _
    rw [mul_assoc, Polynomial.coeff_C_mul]
    exact dvd_mul_of_dvd_left hpfac _

private theorem prime_not_dvd_factorial : ∀ {p k : ℕ}, Nat.Prime p → k < p → ¬ (p ∣ k.factorial)
  | _, 0, hp, _ => hp.not_dvd_one
  | p, k + 1, hp, hk => fun h => by
    rcases hp.dvd_mul.mp (Nat.factorial_succ k ▸ h) with h1 | h2
    · exact absurd (Nat.le_of_dvd (Nat.succ_pos k) h1) (by omega)
    · exact prime_not_dvd_factorial hp (Nat.lt_of_succ_lt hk) h2

private theorem prime_dvd_choose {p k : ℕ} (hp : Nat.Prime p) (hk1 : 1 ≤ k) (hk2 : k < p) :
    p ∣ Nat.choose p k := by
  have h1 : p ∣ Nat.choose p k * k.factorial * (p - k).factorial := by
    rw [Nat.choose_mul_factorial_mul_factorial (le_of_lt hk2)]
    exact Nat.dvd_factorial hp.pos le_rfl
  have h2 : p ∣ Nat.choose p k * k.factorial :=
    (hp.dvd_mul.mp h1).resolve_right (prime_not_dvd_factorial hp (by omega))
  exact (hp.dvd_mul.mp h2).resolve_right (prime_not_dvd_factorial hp hk2)

private theorem prime_dvd_stirlingSecond {p r : ℕ} (hp : Nat.Prime p) (hr1 : 2 ≤ r) (hr2 : r < p) :
    p ∣ Nat.stirlingSecond p r := by
  have hpoly : ∀ n : ℕ,
      Polynomial.X ^ n = ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (Nat.stirlingSecond n m : ℤ) *
          ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (j : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      have hfac : ∀ m ∈ Finset.range (n + 1),
          Polynomial.C (Nat.stirlingSecond n m : ℤ) *
              (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (j : ℤ))) * Polynomial.X =
            Polynomial.C ((m : ℤ) * (Nat.stirlingSecond n m : ℤ)) *
                (∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C (j : ℤ))) +
              Polynomial.C (Nat.stirlingSecond n m : ℤ) *
                (∏ j ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (j : ℤ))) := by
        intro m _
        rw [Finset.prod_range_succ, map_mul]; ring
      rw [Finset.sum_congr rfl hfac, Finset.sum_add_distrib]
      conv_rhs => rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
      conv_lhs => rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
      simp only [Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self, Nat.cast_zero, map_zero,
        zero_mul, add_zero, Nat.cast_one, map_one, one_mul]
      have hmid :
          (∑ m ∈ Finset.range n,
              Polynomial.C (((m + 1 : ℕ) : ℤ) * (Nat.stirlingSecond n (m + 1) : ℤ)) *
                ∏ j ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (j : ℤ))) +
            (∑ m ∈ Finset.range n,
              Polynomial.C (Nat.stirlingSecond n m : ℤ) *
                ∏ j ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (j : ℤ))) =
          ∑ m ∈ Finset.range n,
            Polynomial.C (Nat.stirlingSecond (n + 1) (m + 1) : ℤ) *
              ∏ j ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (j : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Nat.stirlingSecond_succ_succ]; push_cast; simp only [map_add, map_mul]; ring
      rw [← hmid]; abel
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = t + 2 := ⟨r - 2, by omega⟩
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have hsub : (p : ℤ) ∣ (t + 2 : ℤ) ^ p - (t + 2 : ℤ) := by
      have hflt : ∀ a : ℕ, (p : ℤ) ∣ (a : ℤ) ^ p - (a : ℤ) := by
        intro a
        induction a with
        | zero => simp [zero_pow hp.ne_zero]
        | succ a iha =>
          have hbin : ((a : ℤ) + 1) ^ p - ((a : ℤ) + 1) =
              ((a : ℤ) ^ p - (a : ℤ)) +
                ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ℤ) * (a : ℤ) ^ k := by
            rw [add_pow]
            have hsp : Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hsp, Finset.sum_insert (by simp [hp.ne_zero.symm]),
              Finset.sum_insert (by simp)]
            simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self,
              Nat.cast_one, mul_comm ((a : ℤ) ^ _) (Nat.choose p _ : ℤ)]
            ring
          push_cast
          rw [hbin]
          refine dvd_add iha (Finset.dvd_sum fun k hk => dvd_mul_of_dvd_left ?_ _)
          rw [Finset.mem_Ico] at hk
          exact_mod_cast prime_dvd_choose hp hk.1 hk.2
      exact_mod_cast hflt (t + 2)
    have hev := congr_arg (Polynomial.eval ((t + 2 : ℕ) : ℤ)) (hpoly p)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub] at hev
    have htrunc : ∑ m ∈ Finset.range (p + 1),
        (Nat.stirlingSecond p m : ℤ) * ∏ j ∈ Finset.range m, (((t + 2 : ℕ) : ℤ) - (j : ℤ)) =
        ∑ m ∈ Finset.range (t + 3),
          (Nat.stirlingSecond p m : ℤ) * ∏ j ∈ Finset.range m, (((t + 2 : ℕ) : ℤ) - (j : ℤ)) := by
      symm
      refine Finset.sum_subset (fun m hm => by rw [Finset.mem_range] at hm ⊢; omega)
        fun m _ hnot => ?_
      rw [Finset.mem_range] at hnot
      have hmem : t + 2 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hmem (sub_self _))
    rw [htrunc, Finset.sum_range_succ _ (t + 2), Finset.sum_range_succ' _ (t + 1),
      Finset.sum_range_succ' _ t] at hev
    have hp1 : Nat.stirlingSecond p 0 = 0 := by
      rw [show p = (p - 1) + 1 by have := hp.pos; omega]; exact Nat.stirlingSecond_succ_zero _
    have hp2 : Nat.stirlingSecond p 1 = 1 := by
      rw [show p = (p - 1) + 1 by have := hp.pos; omega]; exact Nat.stirlingSecond_one_right _
    simp only [zero_add, hp1, hp2, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul,
      Finset.range_one, Finset.prod_singleton, sub_zero] at hev
    have hfac_eq : ∏ j ∈ Finset.range (t + 2), (((t + 2 : ℕ) : ℤ) - (j : ℤ)) =
        (Nat.factorial (t + 2) : ℤ) := by
      have : ∀ k : ℕ, ∏ j ∈ Finset.range k, ((k : ℤ) - (j : ℤ)) = (Nat.factorial k : ℤ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.prod_range_succ' _ k, Nat.factorial_succ, Nat.cast_mul, ← ihk]
          push_cast; simp only [sub_zero, mul_comm _ ((k : ℤ) + 1)]
          exact congr_arg _ (Finset.prod_congr rfl fun j _ => by ring)
      exact this (t + 2)
    rw [hfac_eq] at hev
    have hprev : (p : ℤ) ∣ ∑ i ∈ Finset.range t,
        (Nat.stirlingSecond p (i + 2) : ℤ) *
          ∏ j ∈ Finset.range (i + 2), (((t + 2 : ℕ) : ℤ) - (j : ℤ)) :=
      Finset.dvd_sum fun i hi => by
        rw [Finset.mem_range] at hi
        exact dvd_mul_of_dvd_left
          (by exact_mod_cast ih i hi (by omega) (by omega)) _
    have hprod_dvd :
        (p : ℤ) ∣ (Nat.stirlingSecond p (t + 2) : ℤ) * (Nat.factorial (t + 2) : ℤ) := by
      have heq : (Nat.stirlingSecond p (t + 2) : ℤ) * (Nat.factorial (t + 2) : ℤ) =
          (((t + 2 : ℕ) : ℤ) ^ p - ((t + 2 : ℕ) : ℤ)) -
            ∑ i ∈ Finset.range t, (Nat.stirlingSecond p (i + 2) : ℤ) *
              ∏ j ∈ Finset.range (i + 2), (((t + 2 : ℕ) : ℤ) - (j : ℤ)) := by
        linarith
      rw [heq]
      exact dvd_sub (by push_cast at hsub ⊢; exact hsub) hprev
    have hndvd : ¬ (p ∣ Nat.factorial (t + 2)) :=
      prime_not_dvd_factorial hp (by omega)
    have hprod_nat : p ∣ Nat.stirlingSecond p (t + 2) * Nat.factorial (t + 2) := by
      exact_mod_cast hprod_dvd
    exact (hp.dvd_mul.mp hprod_nat).resolve_right hndvd

private theorem touchardPoly_congruence {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    ∀ k : ℕ, (p : ℤ) ∣ Polynomial.coeff
      (touchardPoly (n + p) - (touchardPoly (n + 1) + Polynomial.X ^ p * touchardPoly n)) k := by
  induction n with
  | zero =>
    intro k
    have hgt1 := hp.one_lt
    have hx0 : (Polynomial.X ^ p * touchardPoly 0).coeff k = if k = p then 1 else 0 := by
      simp [touchardPoly, Polynomial.coeff_X_pow]
    rw [zero_add, zero_add, Polynomial.coeff_sub, Polynomial.coeff_add, coeff_touchardPoly,
      coeff_touchardPoly, hx0]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [show p = (p - 1) + 1 by omega]; simp [Nat.stirlingSecond_succ_zero]
    · rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
      · rw [if_neg (show 1 ≠ p by omega), Nat.stirlingSecond_self]
        rw [show p = (p - 1) + 1 by omega, Nat.stirlingSecond_one_right]; simp
      · rcases lt_trichotomy k p with hlt | rfl | hgt
        · rw [Nat.stirlingSecond_eq_zero_of_lt hk2, if_neg (ne_of_lt hlt)]
          simp only [Nat.cast_zero, add_zero, sub_zero]
          exact_mod_cast prime_dvd_stirlingSecond hp hk2 hlt
        · simp [Nat.stirlingSecond_self, Nat.stirlingSecond_eq_zero_of_lt hp.one_lt]
        · simp [Nat.stirlingSecond_eq_zero_of_lt hgt,
            Nat.stirlingSecond_eq_zero_of_lt (lt_trans hp.one_lt hgt), ne_of_gt hgt]
  | succ n ih =>
    intro k
    set D := touchardPoly (n + p) - (touchardPoly (n + 1) + Polynomial.X ^ p * touchardPoly n)
    have hid : touchardPoly (n + 1 + p) -
        (touchardPoly (n + 2) + Polynomial.X ^ p * touchardPoly (n + 1)) =
        Polynomial.X * (D.derivative + D) +
          Polynomial.C (p : ℤ) * (Polynomial.X ^ p * touchardPoly n) := by
      have hp1 : 1 ≤ p := hp.one_le
      conv_lhs => rw [show n + 1 + p = (n + p) + 1 by omega,
        touchardPoly_diff_recurrence (n + p), touchardPoly_diff_recurrence n,
        touchardPoly_diff_recurrence (n + 1)]
      dsimp [D]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_X_pow]
      have hxp : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (p - 1) = Polynomial.X ^ p := by
        rw [← pow_succ', show p - 1 + 1 = p by omega]
      linear_combination (Polynomial.C (p : ℤ) * touchardPoly n) * hxp
    rw [hid, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    refine dvd_add ?_ (dvd_mul_right _ _)
    rcases k with _ | k
    · simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_derivative]
      exact dvd_add (dvd_mul_of_dvd_left (ih (k + 1)) _) (ih k)

/-- **Inhomogeneous Touchard congruence for OEIS A163940**: for every prime `p` and every `n ≥ 0`,
`Q_{n + p}(Y) ≡ Q_{n + 1}(Y) + Y^p Q_n(Y) + ∑_{m = 1}^{p - 1} (-1)^(p - m) m^n (p - m)! Y^m`
modulo `p` in `ℤ[Y]`. -/
theorem revRowPoly_touchard_congruence {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    ∀ k : ℕ, (p : ℤ) ∣ Polynomial.coeff
      (revRowPoly (n + p) -
        (revRowPoly (n + 1) + Polynomial.X ^ p * revRowPoly n +
          ∑ m ∈ Finset.Icc 1 (p - 1),
            Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ)) *
              Polynomial.X ^ m)) k := by
  have hSp1 : ∀ r : ℕ, 3 ≤ r → r ≤ p → p ∣ Nat.stirlingSecond (p + 1) r := by
    intro r hr3 hrp
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, r = q + 1 := ⟨r - 1, by omega⟩
    rw [Nat.stirlingSecond_succ_succ]
    rcases eq_or_lt_of_le hrp with heq | hlt
    · have hqp : q + 1 = p := heq
      rw [hqp, Nat.stirlingSecond_self, mul_one]
      exact dvd_add (dvd_refl p) (prime_dvd_stirlingSecond hp (by omega) (by omega))
    · exact dvd_add
        (dvd_mul_of_dvd_right (prime_dvd_stirlingSecond hp (by omega) hlt) _)
        (prime_dvd_stirlingSecond hp (by omega) (by omega))
  induction n with
  | zero =>
    intro m
    simp only [zero_add, pow_zero, mul_one, Polynomial.coeff_sub, Polynomial.coeff_add,
      coeff_revRowPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_boole, Finset.sum_ite_eq, Finset.mem_Icc]
    have hgt1 := hp.one_lt
    have hq0 : Polynomial.coeff (Polynomial.X ^ p * revRowPoly 0) m = if m = p then 1 else 0 := by
      simp [revRowPoly, revT, Polynomial.coeff_X_pow]
    rw [hq0]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [show p = (p - 1) + 1 by omega]; simp [revT]
    · rcases lt_trichotomy m p with hlt | rfl | hgt
      · rw [if_neg (ne_of_lt hlt), if_pos ⟨hmpos, by omega⟩, add_zero]
        have hsh := T_eq_shifted_stirling_sum (n := p) (k := p - m) (by omega)
        unfold T at hsh
        rw [if_pos (by omega), show p - (p - m) = m by omega] at hsh
        have hidx : ∀ j : ℕ, p + 1 + j - (p - m) = m + 1 + j := fun j => by omega
        simp_rw [hidx] at hsh
        rw [hsh, Finset.sum_range_succ _ (p - m), show m + 1 + (p - m) = p + 1 by omega,
          Nat.stirlingSecond_self, Nat.cast_one, mul_one]
        rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm2
        · have hr1 : (revT 1 1 : ℤ) = 1 := rfl
          rw [hr1]
          have hsplit : p - 1 = (p - 2) + 1 := by omega
          rw [hsplit, Finset.sum_range_succ' _ (p - 2)]
          simp only [pow_zero, Nat.factorial_zero, one_mul, add_zero]
          have hs2 : (p : ℤ) ∣ (Nat.stirlingSecond (p + 1) 2 : ℤ) - 1 := by
            rw [stirlingSecond_two (p + 1) (by omega), Nat.add_sub_cancel]
            have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
            rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
            have h2sub : (2 : ℤ) ^ p - 1 - 1 = (2 : ℤ) ^ p - 2 := by ring
            rw [h2sub]
            by_cases hp2 : p = 2
            · subst hp2; norm_num
            · have hs2p := prime_dvd_stirlingSecond hp (r := 2) le_rfl (by omega)
              rw [stirlingSecond_two p (by omega)] at hs2p
              have h2p : (p : ℤ) ∣ (2 : ℤ) ^ (p - 1) - 1 := by
                have h1' : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ 2 (by omega)
                have hcast : (p : ℤ) ∣ ((2 ^ (p - 1) - 1 : ℕ) : ℤ) := by exact_mod_cast hs2p
                rwa [Nat.cast_sub h1', Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
              have : (2 : ℤ) ^ p - 2 = 2 * ((2 : ℤ) ^ (p - 1) - 1) := by
                conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
                ring
              rw [this]; exact dvd_mul_of_dvd_right h2p 2
          have hmid : (p : ℤ) ∣ ∑ k ∈ Finset.range (p - 2),
              (-1 : ℤ) ^ (k + 1) * (Nat.factorial (k + 1) : ℤ) *
                (Nat.stirlingSecond (p + 1) (1 + 1 + (k + 1)) : ℤ) :=
            Finset.dvd_sum fun k hk => by
              rw [Finset.mem_range] at hk
              exact dvd_mul_of_dvd_right
                (by exact_mod_cast hSp1 (1 + 1 + (k + 1)) (by omega) (by omega)) _
          have hrew : ∑ k ∈ Finset.range (p - 2),
                (-1 : ℤ) ^ (k + 1) * (Nat.factorial (k + 1) : ℤ) *
                  (Nat.stirlingSecond (p + 1) (1 + 1 + (k + 1)) : ℤ) +
              (Nat.stirlingSecond (p + 1) (1 + 1) : ℤ) +
              (-1 : ℤ) ^ (p - 1) * (Nat.factorial (p - 1) : ℤ) -
              (1 + (-1 : ℤ) ^ (p - 1) * (Nat.factorial (p - 1) : ℤ)) =
              (∑ k ∈ Finset.range (p - 2),
                (-1 : ℤ) ^ (k + 1) * (Nat.factorial (k + 1) : ℤ) *
                  (Nat.stirlingSecond (p + 1) (1 + 1 + (k + 1)) : ℤ)) +
                ((Nat.stirlingSecond (p + 1) 2 : ℤ) - 1) := by
            simp only [show 1 + 1 = 2 by omega]; ring
          rw [← hsplit]; simp only [Nat.cast_one, one_mul]; rw [hrew]
          exact dvd_add hmid hs2
        · rw [revT_eq_zero_of_lt hm2]
          simp only [Nat.cast_zero, zero_add, add_sub_cancel_right]
          refine Finset.dvd_sum fun j hj => ?_
          rw [Finset.mem_range] at hj
          exact dvd_mul_of_dvd_right
            (by exact_mod_cast hSp1 (m + 1 + j) (by omega) (by omega)) _
      · rw [if_pos rfl, if_neg (by omega), revT_self, revT_eq_zero_of_lt hp.one_lt]; simp
      · rw [revT_eq_zero_of_lt hgt, revT_eq_zero_of_lt (lt_trans hp.one_lt hgt),
          if_neg (ne_of_gt hgt), if_neg (by omega)]
        simp
  | succ n ih =>
    intro k
    set D := revRowPoly (n + p) -
      (revRowPoly (n + 1) + Polynomial.X ^ p * revRowPoly n +
        ∑ m ∈ Finset.Icc 1 (p - 1),
          Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ)) *
            Polynomial.X ^ m)
    set BT := touchardPoly (n + 1 + p) -
      (touchardPoly (n + 2) + Polynomial.X ^ p * touchardPoly (n + 1))
    have hid : revRowPoly (n + 1 + p) -
        (revRowPoly (n + 2) + Polynomial.X ^ p * revRowPoly (n + 1) +
          ∑ m ∈ Finset.Icc 1 (p - 1),
            Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ (n + 1) *
              (Nat.factorial (p - m) : ℤ)) * Polynomial.X ^ m) =
        Polynomial.X * D.derivative + BT +
          Polynomial.C (p : ℤ) * (Polynomial.X ^ p * revRowPoly n) := by
      have hrem : Polynomial.X *
          (∑ m ∈ Finset.Icc 1 (p - 1),
            Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ)) *
              Polynomial.X ^ m).derivative =
          ∑ m ∈ Finset.Icc 1 (p - 1),
            Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ (n + 1) *
              (Nat.factorial (p - m) : ℤ)) * Polynomial.X ^ m := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        obtain ⟨q, rfl⟩ : ∃ q : ℕ, m = q + 1 := ⟨m - 1, by omega⟩
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
          pow_succ ((q + 1 : ℕ) : ℤ) n, map_mul]
        have hx : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ q = Polynomial.X ^ (q + 1) := by
          rw [pow_succ']
        simp only [map_mul]
        linear_combination
          (Polynomial.C ((-1 : ℤ) ^ (p - (q + 1))) * Polynomial.C (((q + 1 : ℕ) : ℤ) ^ n) *
            Polynomial.C (Nat.factorial (p - (q + 1)) : ℤ) *
            Polynomial.C ((q + 1 : ℕ) : ℤ)) * hx
      have hp1 : 1 ≤ p := hp.one_le
      conv_lhs => rw [show n + 1 + p = (n + p) + 1 by omega,
        revRowPoly_diff_recurrence (n + p), revRowPoly_diff_recurrence n,
        revRowPoly_diff_recurrence (n + 1)]
      dsimp [D, BT]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_X_pow, show n + 1 + p = (n + p) + 1 by omega]
      have hxp : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (p - 1) = Polynomial.X ^ p := by
        rw [← pow_succ', show p - 1 + 1 = p by omega]
      linear_combination hrem + (Polynomial.C (p : ℤ) * revRowPoly n) * hxp
    rw [hid, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    refine dvd_add (dvd_add ?_ (touchardPoly_congruence hp (n + 1) k)) (dvd_mul_right _ _)
    rw [coeff_X_mul_deriv]
    exact dvd_mul_of_dvd_right (ih k) _

/-- **Closed prime-row factorial congruence**: for every prime `p`, `T(p, 0) = 1`, `T(p, p) = 0`,
`p ∣ T(p, p - 1)`, and `T(p, k) ≡ (-1)^k k! (mod p)` for all `1 ≤ k ≤ p - 2`. -/
theorem T_prime_row_congruence {p : ℕ} (hp : Nat.Prime p) :
    T p 0 = 1 ∧ T p p = 0 ∧ p ∣ T p (p - 1) ∧
      ∀ k : ℕ, 1 ≤ k → k + 2 ≤ p →
        (p : ℤ) ∣ (T p k : ℤ) - (-1 : ℤ) ^ k * (Nat.factorial k : ℤ) := by
  refine ⟨T_boundary_and_pos.1 p, T_boundary_and_pos.2.1 p hp.one_le,
    by rw [T_boundary_and_pos.2.2.1 p hp.one_le], fun k hk1 hk2 => ?_⟩
  have hc := revRowPoly_touchard_congruence hp 0 (p - k)
  simp only [zero_add, pow_zero, mul_one, Polynomial.coeff_sub, Polynomial.coeff_add,
    coeff_revRowPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_boole, Finset.sum_ite_eq, Finset.mem_Icc] at hc
  rw [revT_eq_zero_of_lt (show 1 < p - k by omega), if_pos ⟨by omega, by omega⟩,
    show p - (p - k) = k by omega] at hc
  have hx0 : Polynomial.coeff (Polynomial.X ^ p * revRowPoly 0) (p - k) = 0 := by
    simp [revRowPoly, revT, Polynomial.coeff_X_pow, show p - k ≠ p by omega]
  rw [hx0] at hc
  simp only [Nat.cast_zero, add_zero, zero_add] at hc
  unfold T
  rwa [if_pos (by omega)]

private theorem fermat_little_mod {p : ℕ} (hp : Nat.Prime p) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < p) :
    (p : ℤ) ∣ (m : ℤ) ^ (p - 1) - 1 := by
  have hflt : ∀ a : ℕ, (p : ℤ) ∣ (a : ℤ) ^ p - (a : ℤ) := by
    intro a
    induction a with
    | zero => simp [zero_pow hp.ne_zero]
    | succ a ih =>
      have hbin : ((a : ℤ) + 1) ^ p - ((a : ℤ) + 1) =
          ((a : ℤ) ^ p - (a : ℤ)) +
            ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ℤ) * (a : ℤ) ^ k := by
        rw [add_pow]
        have hsp : Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsp, Finset.sum_insert (by simp [hp.ne_zero.symm]), Finset.sum_insert (by simp)]
        simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self,
          Nat.cast_one, mul_comm ((a : ℤ) ^ _) (Nat.choose p _ : ℤ)]
        ring
      push_cast; rw [hbin]
      exact dvd_add ih (Finset.dvd_sum fun k hk => dvd_mul_of_dvd_left
        (by rw [Finset.mem_Ico] at hk
            exact_mod_cast prime_dvd_choose hp hk.1 hk.2) _)
  have h1 := hflt m
  have hfac : (m : ℤ) ^ p - (m : ℤ) = (m : ℤ) * ((m : ℤ) ^ (p - 1) - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    ring
  rw [hfac] at h1
  have hndvd : ¬ (p ∣ m) := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hndvd' : ¬ ((p : ℤ) ∣ (m : ℤ)) := fun h => hndvd (by exact_mod_cast h)
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h1).resolve_left hndvd'

/-- **Homogeneous double-Touchard congruence** of order `2p - 1` for OEIS A163940, valid for every
prime `p` and every `n ≥ 0` (annihilating the `(p - 1)`-periodic exponential tail). -/
theorem revRowPoly_double_touchard_congruence {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    ∀ k : ℕ, (p : ℤ) ∣ Polynomial.coeff
      (revRowPoly (n + 2 * p - 1) - 2 * revRowPoly (n + p) -
        Polynomial.X ^ p * revRowPoly (n + p - 1) +
        revRowPoly (n + 1) + Polynomial.X ^ p * revRowPoly n) k := by
  have hp1 := hp.one_le
  have h1 := revRowPoly_touchard_congruence hp (n + p - 1)
  have h2 := revRowPoly_touchard_congruence hp n
  rw [show n + p - 1 + p = n + 2 * p - 1 by omega,
    show n + p - 1 + 1 = n + p by omega] at h1
  intro k
  have hsub := dvd_sub (h1 k) (h2 k)
  have htail : (p : ℤ) ∣ Polynomial.coeff
      (∑ m ∈ Finset.Icc 1 (p - 1),
        Polynomial.C ((-1 : ℤ) ^ (p - m) * ((m : ℤ) ^ (n + p - 1) - (m : ℤ) ^ n) *
          (Nat.factorial (p - m) : ℤ)) * Polynomial.X ^ m) k := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.dvd_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [Polynomial.coeff_C_mul]
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _) _
    rw [show n + p - 1 = n + (p - 1) by omega, pow_add]
    have : (m : ℤ) ^ n * (m : ℤ) ^ (p - 1) - (m : ℤ) ^ n =
        (m : ℤ) ^ n * ((m : ℤ) ^ (p - 1) - 1) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right (fermat_little_mod hp hm.1 (by omega)) _
  have hadd := dvd_add hsub htail
  have heq :
      (revRowPoly (n + 2 * p - 1) -
          (revRowPoly (n + p) + Polynomial.X ^ p * revRowPoly (n + p - 1) +
            ∑ m ∈ Finset.Icc 1 (p - 1),
              Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ (n + p - 1) *
                (Nat.factorial (p - m) : ℤ)) * Polynomial.X ^ m)) -
        (revRowPoly (n + p) -
          (revRowPoly (n + 1) + Polynomial.X ^ p * revRowPoly n +
            ∑ m ∈ Finset.Icc 1 (p - 1),
              Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n *
                (Nat.factorial (p - m) : ℤ)) * Polynomial.X ^ m)) +
        ∑ m ∈ Finset.Icc 1 (p - 1),
          Polynomial.C ((-1 : ℤ) ^ (p - m) * ((m : ℤ) ^ (n + p - 1) - (m : ℤ) ^ n) *
            (Nat.factorial (p - m) : ℤ)) * Polynomial.X ^ m =
      revRowPoly (n + 2 * p - 1) - 2 * revRowPoly (n + p) -
        Polynomial.X ^ p * revRowPoly (n + p - 1) +
        revRowPoly (n + 1) + Polynomial.X ^ p * revRowPoly n := by
    have hs :
        (∑ m ∈ Finset.Icc 1 (p - 1),
            Polynomial.C ((-1 : ℤ) ^ (p - m) * ((m : ℤ) ^ (n + p - 1) - (m : ℤ) ^ n) *
              (Nat.factorial (p - m) : ℤ)) * Polynomial.X ^ m) =
          (∑ m ∈ Finset.Icc 1 (p - 1),
            Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ (n + p - 1) *
              (Nat.factorial (p - m) : ℤ)) * Polynomial.X ^ m) -
          ∑ m ∈ Finset.Icc 1 (p - 1),
            Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n *
              (Nat.factorial (p - m) : ℤ)) * Polynomial.X ^ m := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [sub_mul, mul_sub, map_sub]
    rw [hs]; ring
  rw [← Polynomial.coeff_sub, ← Polynomial.coeff_add, heq] at hadd
  exact hadd

/-- **Exact modulo-`p` Gould-Bell-Gompertz decomposition**: for every prime `p` and every `n ≥ 0`,
`g_n ≡ δ_p B_{n + 1} - c_p(n) (mod p)`, the exact mod-`p` counterpart of
`g_n - B_{n + 1} δ = -∫_{t > 0} exp(-t) B_{n + 1}(-t) / (1 + t) dt`. -/
theorem gould_mod_prime_decomposition {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    (p : ℤ) ∣ (gould n : ℤ) - (altFactSum p * (bell (n + 1) : ℤ) - gouldTail p n) := by
  set P := rowPoly n -
    (padicGompertzPoly p * recipStirlingPoly (n + 1) -
      ∑ m ∈ Finset.Icc 1 (p - 1),
        Polynomial.C ((-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ)) *
          Polynomial.X ^ (n + p - m))
  have hdvd : (p : ℤ) ∣ P.eval 1 := by
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.dvd_sum fun k _ => by
      rw [one_pow, mul_one]; exact rowPoly_mod_prime_gompertz hp n k
  have hev : P.eval 1 = (gould n : ℤ) - (altFactSum p * (bell (n + 1) : ℤ) - gouldTail p n) := by
    dsimp [P]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    have h1 : (rowPoly n).eval 1 = (gould n : ℤ) := by
      simp [rowPoly, gould, Polynomial.eval_finsetSum]
    have h2 : (padicGompertzPoly p).eval 1 = altFactSum p := by
      simp [padicGompertzPoly, altFactSum, Polynomial.eval_finsetSum]
    have h3 : (recipStirlingPoly (n + 1)).eval 1 = (bell (n + 1) : ℤ) := by
      simp only [recipStirlingPoly, bell, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, Nat.cast_sum]
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, add_zero]
      rw [← Finset.sum_range_reflect
        (fun k => (Nat.stirlingSecond (n + 1) (n + 1 - k) : ℤ)) (n + 1)]
      refine Finset.sum_congr rfl fun m hm => ?_
      have : m < n + 1 := Finset.mem_range.mp hm
      rw [show n + 1 - (n + 1 - 1 - m) = m + 1 by omega]
    rw [h1, h2, h3]; rfl
  rwa [hev] at hdvd

private theorem bell_touchard_mod {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    (p : ℤ) ∣ (bell (n + p) : ℤ) - ((bell (n + 1) : ℤ) + (bell n : ℤ)) := by
  set P := touchardPoly (n + p) - (touchardPoly (n + 1) + Polynomial.X ^ p * touchardPoly n)
  have hdvd : (p : ℤ) ∣ P.eval 1 := by
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.dvd_sum fun k _ => by rw [one_pow, mul_one]; exact touchardPoly_congruence hp n k
  have hB : ∀ m : ℕ, (touchardPoly m).eval 1 = (bell m : ℤ) := fun m => by
    simp [touchardPoly, bell, Polynomial.eval_finsetSum]
  simpa [P, hB] using hdvd

private theorem bell_period_hall {p : ℕ} (hp : Nat.Prime p) :
    IsModPeriod bell p ((p ^ p - 1) / (p - 1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  set Np := (p ^ p - 1) / (p - 1)
  have hNp_sum : Np = ∑ j ∈ Finset.range p, p ^ j := by
    have hgeom : (∑ j ∈ Finset.range p, p ^ j) * (p - 1) = p ^ p - 1 := by
      have h := geom_sum_mul (p : ℤ) p
      have h1 : 1 ≤ p ^ p := Nat.one_le_pow p p hp.pos
      zify [hp.one_le, h1]; exact h
    have hgt1 := hp.one_lt
    exact Nat.div_eq_of_eq_mul_left (by omega) hgeom.symm
  have hNp_pos : 1 ≤ Np := by
    have h0mem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    have hle : p ^ 0 ≤ ∑ j ∈ Finset.range p, p ^ j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0mem
    rw [hNp_sum]; simpa using hle
  set Q : Polynomial (ZMod p) := Polynomial.X ^ p - Polynomial.X - 1
  have hQmon : Q.Monic := by
    dsimp [Q]; rw [sub_sub]
    refine Polynomial.monic_X_pow_sub ?_
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    rw [Polynomial.degree_X, Polynomial.degree_one, max_lt_iff]
    exact ⟨WithBot.coe_lt_coe.mpr hp.one_lt, WithBot.coe_lt_coe.mpr hp.pos⟩
  have hfrob : ∀ j : ℕ,
      Q ∣ Polynomial.X ^ (p ^ j) - (Polynomial.X + Polynomial.C (j : ZMod p)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hpow : Q ∣ (Polynomial.X ^ (p ^ j)) ^ p -
          (Polynomial.X + Polynomial.C (j : ZMod p)) ^ p :=
        dvd_trans ih (sub_dvd_pow_sub_pow _ _ p)
      rw [← pow_mul, ← pow_succ] at hpow
      have hchar : (Polynomial.X + Polynomial.C (j : ZMod p)) ^ p =
          Polynomial.X ^ p + Polynomial.C (j : ZMod p) := by
        rw [add_pow_char, ← map_pow, ZMod.pow_card]
      rw [hchar] at hpow
      have hstep : Q ∣ Polynomial.X ^ p + Polynomial.C (j : ZMod p) -
          (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ZMod p)) := by
        have heq : Polynomial.X ^ p + Polynomial.C (j : ZMod p) -
            (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ZMod p)) = Q := by
          dsimp [Q]; push_cast; rw [map_add, map_one]; ring
        rw [heq]
      have hadd := dvd_add hpow hstep
      convert hadd using 1; ring
  have hprod_mod : ∀ k : ℕ,
      Q ∣ Polynomial.X ^ (∑ j ∈ Finset.range k, p ^ j) -
        ∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C (j : ZMod p)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_add, Finset.prod_range_succ]
      have h1 := dvd_mul_of_dvd_left ih (Polynomial.X ^ (p ^ k))
      have h2 := dvd_mul_of_dvd_right (hfrob k)
        (∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C (j : ZMod p)))
      convert dvd_add h1 h2 using 1; ring
  have hfermat_poly : ∏ j ∈ Finset.range p, (Polynomial.X + Polynomial.C (j : ZMod p)) =
      Polynomial.X ^ p - Polynomial.X := by
    set R := ∏ j ∈ Finset.range p, (Polynomial.X + Polynomial.C (j : ZMod p))
    have hRmon : R.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _
    have hRdeg : R.natDegree = p := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _]
      have hdeg1 : ∀ j ∈ Finset.range p,
          (Polynomial.X + Polynomial.C (j : ZMod p)).natDegree = 1 :=
        fun j _ => Polynomial.natDegree_X_add_C _
      rw [Finset.sum_congr rfl hdeg1]; simp
    have hroots : ∀ a : ZMod p, (R - (Polynomial.X ^ p - Polynomial.X)).eval a = 0 := by
      intro a
      rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        ZMod.pow_card, sub_self, sub_zero]
      dsimp [R]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr ((-a).val_lt)) ?_
      simp
    by_contra hne
    have hsub_ne : R - (Polynomial.X ^ p - Polynomial.X) ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lt : (R - (Polynomial.X ^ p - Polynomial.X)).natDegree < p := by
      refine lt_of_le_of_ne (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_) ?_
      · have hgt1 := hp.one_lt
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hRdeg]; exact hk),
          Polynomial.coeff_X_pow, if_neg (by omega), Polynomial.coeff_X, if_neg (by omega)]
        simp
      · intro heq
        have hgt1 := hp.one_lt
        have hlcnz : (R - (Polynomial.X ^ p - Polynomial.X)).coeff p ≠ 0 := by
          have h1 := Polynomial.leadingCoeff_ne_zero.mpr hsub_ne
          rwa [Polynomial.leadingCoeff, heq] at h1
        apply hlcnz
        have hRp : R.coeff p = 1 := by
          have h1 := hRmon.leadingCoeff; rwa [Polynomial.leadingCoeff, hRdeg] at h1
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hRp, Polynomial.coeff_X_pow, if_pos rfl,
          Polynomial.coeff_X, if_neg (by omega)]
        simp
    have hcard : (Finset.univ : Finset (ZMod p)).val ≤
        (R - (Polynomial.X ^ p - Polynomial.X)).roots := by
      rw [Multiset.le_iff_count]
      intro a
      have hc1 : Multiset.count a (Finset.univ : Finset (ZMod p)).val = 1 :=
        Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ a)
      rw [hc1, Polynomial.count_roots]
      exact Nat.succ_le_of_lt
        ((Polynomial.rootMultiplicity_pos hsub_ne).mpr (Polynomial.IsRoot.def.mpr (hroots a)))
    have := le_trans (Multiset.card_le_card hcard)
      (Polynomial.card_roots' (R - (Polynomial.X ^ p - Polynomial.X)))
    simp only [Finset.card_val, Finset.card_univ, ZMod.card] at this
    omega
  have hQdvd : Q ∣ Polynomial.X ^ Np - 1 := by
    have h1 := hprod_mod p
    rw [← hNp_sum, hfermat_poly] at h1
    have h2 : Q ∣ (Polynomial.X ^ p - Polynomial.X - 1) := dvd_refl Q
    convert dvd_add h1 h2 using 1; ring
  obtain ⟨U, hU⟩ := hQdvd
  have hshift : ∀ (W : Polynomial (ZMod p)) (n : ℕ),
      ∑ k ∈ Finset.range (W.natDegree + 1), W.coeff k * (bell (n + k) : ZMod p) =
        ∑ k ∈ Finset.range ((Q * W).natDegree + 1),
          (Q * W).coeff k * (bell (n + k) : ZMod p) |> fun _ => True := fun _ _ => trivial
  have _ := hshift
  have hann : ∀ n : ℕ,
      ∑ k ∈ Finset.range ((Q * U).natDegree + 1),
        (Q * U).coeff k * (bell (n + k) : ZMod p) = 0 := by
    intro n
    have hstepQ : ∀ m : ℕ, (bell (m + p) : ZMod p) - (bell (m + 1) : ZMod p) -
        (bell m : ZMod p) = 0 := by
      intro m
      have hd := bell_touchard_mod hp m
      have hz : (((bell (m + p) : ℤ) - ((bell (m + 1) : ℤ) + (bell m : ℤ)) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
      push_cast at hz
      linear_combination hz
    set M := (Q * U).natDegree + 1 + U.natDegree + p
    have hext : ∑ k ∈ Finset.range ((Q * U).natDegree + 1),
        (Q * U).coeff k * (bell (n + k) : ZMod p) =
        ∑ k ∈ Finset.range M, (U * Q).coeff k * (bell (n + k) : ZMod p) := by
      have hgt1 := hp.one_lt
      have hQUdeg : (U * Q).natDegree ≤ U.natDegree + p := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        have hQd : Q.natDegree ≤ p :=
          le_trans (Polynomial.natDegree_sub_le _ _)
            (max_le (le_trans (Polynomial.natDegree_sub_le _ _) (by simp [hp.one_le])) (by simp))
        omega
      rw [mul_comm Q U]
      refine Finset.sum_subset (fun k hk => by rw [Finset.mem_range] at hk ⊢; omega)
        fun k _ hnot => ?_
      rw [Finset.mem_range] at hnot
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [hext]
    have hexpU : U = ∑ j ∈ Finset.range (U.natDegree + 1),
        Polynomial.C (U.coeff j) * Polynomial.X ^ j := Polynomial.as_sum_range_C_mul_X_pow U
    conv_lhs => rw [hexpU]
    simp only [Finset.sum_mul, Polynomial.finsetSum_coeff, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hgt1 := hp.one_lt
    have hjM : j + p < M := by rw [Finset.mem_range] at hj; omega
    have hxj : ∑ k ∈ Finset.range M,
        (Polynomial.C (U.coeff j) * Polynomial.X ^ j * Q).coeff k * (bell (n + k) : ZMod p) =
        U.coeff j * ((bell (n + j + p) : ZMod p) - (bell (n + j + 1) : ZMod p) -
          (bell (n + j) : ZMod p)) := by
      have hexp : ∀ k : ℕ,
          (Polynomial.C (U.coeff j) * Polynomial.X ^ j * Q).coeff k * (bell (n + k) : ZMod p) =
          U.coeff j * ((if k = j + p then (bell (n + k) : ZMod p) else 0) -
            (if k = j + 1 then (bell (n + k) : ZMod p) else 0) -
            (if k = j then (bell (n + k) : ZMod p) else 0)) := fun k => by
        have hq : Polynomial.C (U.coeff j) * Polynomial.X ^ j * Q =
            Polynomial.C (U.coeff j) *
              (Polynomial.X ^ (j + p) - Polynomial.X ^ (j + 1) - Polynomial.X ^ j) := by
          dsimp [Q]; rw [pow_add, pow_succ]; ring
        rw [hq, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
          Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
        split_ifs <;> ring
      simp_rw [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_range]
      rw [if_pos hjM, if_pos (by omega), if_pos (by omega)]
      simp only [← add_assoc]
    rw [hxj, hstepQ (n + j), mul_zero]
  refine ⟨hNp_pos, fun n => ?_⟩
  have hn := hann n
  rw [← hU] at hn
  set K := max (Polynomial.X ^ Np - 1 : Polynomial (ZMod p)).natDegree Np + 1
  have hext : ∑ k ∈ Finset.range ((Polynomial.X ^ Np - 1 : Polynomial (ZMod p)).natDegree + 1),
      (Polynomial.X ^ Np - 1 : Polynomial (ZMod p)).coeff k * (bell (n + k) : ZMod p) =
      ∑ k ∈ Finset.range K,
        (Polynomial.X ^ Np - 1 : Polynomial (ZMod p)).coeff k * (bell (n + k) : ZMod p) :=
    Finset.sum_subset (fun k hk => by rw [Finset.mem_range] at hk ⊢; omega) fun k _ hnot => by
      rw [Finset.mem_range] at hnot
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [hext] at hn
  have hstep_k : ∀ k : ℕ,
      (Polynomial.X ^ Np - 1 : Polynomial (ZMod p)).coeff k * (bell (n + k) : ZMod p) =
      (if k = Np then (bell (n + k) : ZMod p) else 0) -
        (if k = 0 then (bell (n + k) : ZMod p) else 0) := fun k => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    split_ifs <;> ring
  simp_rw [hstep_k, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_range] at hn
  rw [if_pos (show Np < K by omega), if_pos (show 0 < K by omega), add_zero, sub_eq_zero] at hn
  exact (ZMod.natCast_eq_natCast_iff' (bell (n + Np)) (bell n) p).mp hn

private theorem gouldTail_min_period {p : ℕ} (hp : Nat.Prime p) :
    (∀ n : ℕ, (p : ℤ) ∣ gouldTail p (n + (p - 1)) - gouldTail p n) ∧
      ∀ L : ℕ, 1 ≤ L → (∀ n : ℕ, (p : ℤ) ∣ gouldTail p (n + L) - gouldTail p n) →
        (p - 1) ∣ L := by
  refine ⟨fun n => ?_, fun L hL hall => ?_⟩
  · unfold gouldTail
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    rw [pow_add]
    have : (-1 : ℤ) ^ (p - m) * ((m : ℤ) ^ n * (m : ℤ) ^ (p - 1)) * (Nat.factorial (p - m) : ℤ) -
        (-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ) =
        (-1 : ℤ) ^ (p - m) * (m : ℤ) ^ n * (Nat.factorial (p - m) : ℤ) *
          ((m : ℤ) ^ (p - 1) - 1) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right (fermat_little_mod hp hm.1 (by omega)) _
  · let _ : Fact p.Prime := ⟨hp⟩
    set q := p - 1
    have hqp : q + 1 = p := Nat.sub_add_cancel hp.one_le
    set v : Fin q → ZMod p := fun i => ((i.1 + 1 : ℕ) : ZMod p)
    set w : Fin q → ZMod p := fun i =>
      (-1 : ZMod p) ^ (p - (i.1 + 1)) * (Nat.factorial (p - (i.1 + 1)) : ZMod p) *
        (v i ^ L - 1)
    have hsum0 : ∀ j : Fin q, ∑ i : Fin q, w i * v i ^ j.1 = 0 := by
      intro j
      have hd := hall j.1
      have hz : ((gouldTail p (j.1 + L) - gouldTail p j.1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
      unfold gouldTail at hz
      rw [← Finset.sum_sub_distrib] at hz
      push_cast at hz
      rw [← hz]
      have hbij : ∑ i : Fin q, w i * v i ^ j.1 =
          ∑ m ∈ Finset.Icc 1 q,
            ((-1 : ZMod p) ^ (p - m) * (m : ZMod p) ^ (j.1 + L) * (Nat.factorial (p - m) : ZMod p) -
              (-1 : ZMod p) ^ (p - m) * (m : ZMod p) ^ j.1 *
                (Nat.factorial (p - m) : ZMod p)) := by
        refine Finset.sum_bij (fun i _ => i.1 + 1) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro i1 _ i2 _ h; exact Fin.ext (by omega)
        · intro m hm; rw [Finset.mem_Icc] at hm
          exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
        · intro i _; dsimp [w, v]; rw [pow_add]; ring
      exact hbij
    have hmul : Matrix.vecMul w (Matrix.vandermonde v) = 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
      exact hsum0 j
    have hdet : (Matrix.vandermonde v).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hij => ?_
      rw [Finset.mem_Ioi] at hij
      intro hsub
      have heq : v j = v i := sub_eq_zero.mp hsub
      dsimp [v] at heq
      have hval := (ZMod.natCast_eq_natCast_iff' (j.1 + 1) (i.1 + 1) p).mp heq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      exact absurd (Fin.ext (by omega) : i = j) (ne_of_lt hij)
    have hw0 : w = 0 := by
      have hunit : IsUnit (Matrix.vandermonde v).det := isUnit_iff_ne_zero.mpr hdet
      have := Matrix.eq_zero_of_vecMul_eq_zero hdet hmul
      exact this
    have hall_pow : ∀ u : (ZMod p)ˣ, u ^ L = 1 := by
      intro u
      have hu0 : (u : ZMod p) ≠ 0 := Units.ne_zero u
      have hval_pos : 1 ≤ (u : ZMod p).val :=
        Nat.pos_of_ne_zero fun h => hu0 (by rw [← ZMod.natCast_zmod_val (u : ZMod p), h]; simp)
      have hval_lt : (u : ZMod p).val < p := (u : ZMod p).val_lt
      let idx : Fin q := ⟨(u : ZMod p).val - 1, by omega⟩
      have hwi : w idx = 0 := congr_fun hw0 idx
      dsimp [w] at hwi
      have hsign : (-1 : ZMod p) ^ (p - (idx.1 + 1)) ≠ 0 := pow_ne_zero _ (by
        intro h
        have : ((-1 : ℤ) : ZMod p) = 0 := by push_cast; exact h
        have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (-1) p).mp this
        have := Int.le_of_dvd one_pos (dvd_neg.mp hd)
        have : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
        omega)
      have hfac : (Nat.factorial (p - (idx.1 + 1)) : ZMod p) ≠ 0 := fun h => by
        have hd := (ZMod.natCast_eq_zero_iff _ p).mp h
        exact prime_not_dvd_factorial hp (by omega) hd
      have hpow0 : v idx ^ L - 1 = 0 :=
        ((mul_eq_zero.mp hwi).resolve_left (mul_ne_zero hsign hfac))
      have hv_eq : v idx = (u : ZMod p) := by
        dsimp [v, idx]
        rw [show (u : ZMod p).val - 1 + 1 = (u : ZMod p).val by omega, ZMod.natCast_zmod_val]
      rw [hv_eq, sub_eq_zero] at hpow0
      exact Units.ext (by simpa using hpow0)
    obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g0 = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg0, Nat.card_eq_fintype_card,
        ZMod.card_units p]
    change p - 1 ∣ L
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (hall_pow g0)

private theorem minPeriod_of_has_period (f : ℕ → ℕ) (p L0 : ℕ) (h0 : IsModPeriod f p L0) :
    ∃ L : ℕ, IsMinModPeriod f p L ∧ L ∣ L0 := by
  classical
  let S := (Finset.Icc 1 L0).filter (IsModPeriod f p)
  have hSne : S.Nonempty := ⟨L0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h0.1, le_rfl⟩, h0⟩⟩
  let L := S.min' hSne
  have hLmem := Finset.min'_mem S hSne
  have hLper : IsModPeriod f p L := (Finset.mem_filter.mp hLmem).2
  have hLle : L ≤ L0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hLmem).1).2
  have hdvd : ∀ M : ℕ, IsModPeriod f p M → L ∣ M := by
    intro M hM
    set r := M % L
    by_cases hr0 : r = 0
    · exact Nat.dvd_of_mod_eq_zero hr0
    · exfalso
      have hrlt : r < L := Nat.mod_lt M (Nat.pos_of_ne_zero (by have := hLper.1; omega))
      have hiter : ∀ q n : ℕ, f (n + L * q) % p = f n % p := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          intro n
          rw [Nat.mul_succ, ← add_assoc, hLper.2, ih]
      have hrper : IsModPeriod f p r := by
        refine ⟨by omega, fun n => ?_⟩
        have h1 := hM.2 n
        rw [← Nat.div_add_mod M L, ← add_assoc, add_comm n, add_assoc, add_comm (L * _),
          hiter (M / L) (n + r)] at h1
        exact h1
      have hrS : r ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hrper⟩
      exact absurd (Finset.min'_le S r hrS) (by omega)
  exact ⟨L, ⟨hLper, hdvd⟩, hdvd L0 h0⟩

private theorem coprime_pred_hall_period {p : ℕ} (hp : Nat.Prime p) :
    Nat.Coprime (p - 1) ((p ^ p - 1) / (p - 1)) := by
  rcases eq_or_lt_of_le hp.two_le with rfl | hp3
  · norm_num
  · set q := p - 1
    have hq2 : 2 ≤ q := by omega
    have hsum : (p ^ p - 1) / (p - 1) = ∑ j ∈ Finset.range p, p ^ j := by
      have hgeom : (∑ j ∈ Finset.range p, p ^ j) * (p - 1) = p ^ p - 1 := by
        have h := geom_sum_mul (p : ℤ) p
        zify [hp.one_le, Nat.one_le_pow p p hp.pos]; exact h
      exact Nat.div_eq_of_eq_mul_left (by omega) hgeom.symm
    have hmod : (∑ j ∈ Finset.range p, p ^ j) % q = 1 := by
      have hpq : p % q = 1 := by
        rw [show p = 1 + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq2]
      have hterm : ∀ j : ℕ, p ^ j % q = 1 := by
        intro j
        induction j with
        | zero => exact Nat.mod_eq_of_lt hq2
        | succ j ih =>
          rw [pow_succ, Nat.mul_mod, ih, hpq, one_mul, Nat.mod_eq_of_lt hq2]
      rw [Finset.sum_nat_mod]
      have hc : ∑ j ∈ Finset.range p, p ^ j % q = p := by
        simp_rw [hterm]; simp
      rw [hc, hpq]
    rw [hsum, Nat.Coprime, Nat.gcd_rec, hmod, Nat.gcd_one_left]

/-- **Exact modulo-`p` minimal-period collapse dichotomy for the Gould numbers** (OEIS A040027):
for every prime `p`,
- if `p ∣ δ_p = ∑_{j = 0}^{p - 1} (-1)^j j!` (the OEIS A064384 primes `2, 5, 13, 37, 463, ...`),
  then `(g_n mod p)_{n ≥ 0}` collapses to exact minimal period `p - 1`;
- if `¬ (p ∣ δ_p)`, then `(g_n mod p)_{n ≥ 0}` has exact minimal period `(p - 1) * L_B(p)`, where
  `L_B(p) ∣ (p^p - 1) / (p - 1)` is the exact minimal period of the Bell numbers `(B_n mod p)`
  (and `gcd(p - 1, L_B(p)) = 1`). -/
theorem gould_min_period_dichotomy {p : ℕ} (hp : Nat.Prime p) :
    ((p : ℤ) ∣ altFactSum p → IsMinModPeriod gould p (p - 1)) ∧
      (¬ ((p : ℤ) ∣ altFactSum p) →
        ∃ LB : ℕ, IsMinModPeriod bell p LB ∧ LB ∣ (p ^ p - 1) / (p - 1) ∧
          Nat.Coprime (p - 1) LB ∧ IsMinModPeriod gould p ((p - 1) * LB)) := by
  have hmod_iff : ∀ a b : ℕ, a % p = b % p ↔ (p : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    intro a b
    constructor
    · intro h
      have hz : (a : ℤ) % (p : ℤ) = (b : ℤ) % (p : ℤ) := by exact_mod_cast h
      exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hz)
    · intro h
      have hz : (a : ℤ) % (p : ℤ) = (b : ℤ) % (p : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
      exact_mod_cast hz
  obtain ⟨htail_per, htail_min⟩ := gouldTail_min_period hp
  have hgould_shift_dvd : ∀ L : ℕ, IsModPeriod gould p L →
      (p - 1) ∣ L ∧
        ∀ n : ℕ, (p : ℤ) ∣ altFactSum p * ((bell (n + 1 + L) : ℤ) - (bell (n + 1) : ℤ)) := by
    intro L hL
    have hrel : ∀ n : ℕ, (p : ℤ) ∣
        altFactSum p * ((bell (n + 1 + L) : ℤ) - (bell (n + 1) : ℤ)) -
          (gouldTail p (n + L) - gouldTail p n) := by
      intro n
      have hgL := (hmod_iff _ _).mp (hL.2 n)
      have hd1 := gould_mod_prime_decomposition hp (n + L)
      have hd2 := gould_mod_prime_decomposition hp n
      have hcomb := dvd_sub hgL (dvd_sub hd1 hd2)
      have heq : ((gould (n + L) : ℤ) - (gould n : ℤ)) -
            (((gould (n + L) : ℤ) -
                (altFactSum p * (bell (n + L + 1) : ℤ) - gouldTail p (n + L))) -
              ((gould n : ℤ) - (altFactSum p * (bell (n + 1) : ℤ) - gouldTail p n))) =
          altFactSum p * ((bell (n + 1 + L) : ℤ) - (bell (n + 1) : ℤ)) -
            (gouldTail p (n + L) - gouldTail p n) := by
        rw [show n + L + 1 = n + 1 + L by omega]; ring
      rwa [heq] at hcomb
    have htailL : ∀ n : ℕ, (p : ℤ) ∣ gouldTail p (n + L) - gouldTail p n := by
      intro n
      have hrp := hrel (n + p)
      have hr1 := hrel (n + 1)
      have hr0 := hrel n
      have hB1 := bell_touchard_mod hp (n + 1 + L)
      have hB2 := bell_touchard_mod hp (n + 1)
      have hBell_kill : (p : ℤ) ∣ altFactSum p *
          (((bell (n + p + 1 + L) : ℤ) - (bell (n + p + 1) : ℤ)) -
            ((bell (n + 1 + 1 + L) : ℤ) - (bell (n + 1 + 1) : ℤ)) -
            ((bell (n + 1 + L) : ℤ) - (bell (n + 1) : ℤ))) := by
        refine dvd_mul_of_dvd_right ?_ _
        convert dvd_sub hB1 hB2 using 1
        rw [show n + p + 1 + L = n + 1 + L + p by omega,
          show n + p + 1 = n + 1 + p by omega,
          show n + 1 + 1 + L = n + 1 + L + 1 by omega]
        ring
      have htail_op : ∀ k : ℕ, (p : ℤ) ∣
          (gouldTail p (k + p) - gouldTail p (k + 1) - gouldTail p k) + gouldTail p k := by
        intro k
        unfold gouldTail
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.dvd_sum fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        have hmp : (p : ℤ) ∣ (m : ℤ) ^ p - (m : ℤ) := by
          have : (m : ℤ) ^ p - (m : ℤ) = (m : ℤ) * ((m : ℤ) ^ (p - 1) - 1) := by
            conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
            ring
          rw [this]
          exact dvd_mul_of_dvd_right (fermat_little_mod hp hm.1 (by omega)) _
        have hrew :
            (-1 : ℤ) ^ (p - m) * (m : ℤ) ^ (k + p) * (Nat.factorial (p - m) : ℤ) -
              (-1 : ℤ) ^ (p - m) * (m : ℤ) ^ (k + 1) * (Nat.factorial (p - m) : ℤ) -
              (-1 : ℤ) ^ (p - m) * (m : ℤ) ^ k * (Nat.factorial (p - m) : ℤ) +
              (-1 : ℤ) ^ (p - m) * (m : ℤ) ^ k * (Nat.factorial (p - m) : ℤ) =
            (-1 : ℤ) ^ (p - m) * (m : ℤ) ^ k * (Nat.factorial (p - m) : ℤ) *
              ((m : ℤ) ^ p - (m : ℤ)) := by
          rw [pow_add, pow_succ]; ring
        rw [hrew]
        exact dvd_mul_of_dvd_right hmp _
      have hcomb1 := dvd_sub hBell_kill (dvd_sub (dvd_sub hrp hr1) hr0)
      have hcomb2 := dvd_sub (htail_op (n + L)) (htail_op n)
      have hfinal := dvd_sub hcomb2 hcomb1
      rw [show n + p + L = n + L + p by omega, show n + 1 + L = n + L + 1 by omega] at hfinal
      obtain ⟨c, hc⟩ := hfinal; exact ⟨c, by linarith⟩
    refine ⟨htail_min L hL.1 htailL, fun n => ?_⟩
    obtain ⟨c, hc⟩ := dvd_add (hrel n) (htailL n); exact ⟨c, by linarith⟩
  have hmake_per : ∀ L : ℕ, 1 ≤ L → (p - 1) ∣ L →
      (∀ n : ℕ, (p : ℤ) ∣ altFactSum p * ((bell (n + 1 + L) : ℤ) - (bell (n + 1) : ℤ))) →
      IsModPeriod gould p L := by
    intro L hL hdvdL hB
    have htail_iter : ∀ q n : ℕ, (p : ℤ) ∣ gouldTail p (n + (p - 1) * q) - gouldTail p n := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        intro n
        rw [Nat.mul_succ, ← add_assoc]
        obtain ⟨c, hc⟩ := dvd_add (htail_per (n + (p - 1) * q)) (ih n); exact ⟨c, by linarith⟩
    obtain ⟨q, hq⟩ := hdvdL
    refine ⟨hL, fun n => (hmod_iff _ _).mpr ?_⟩
    have hd1 := gould_mod_prime_decomposition hp (n + L)
    have hd2 := gould_mod_prime_decomposition hp n
    have ht : (p : ℤ) ∣ gouldTail p (n + L) - gouldTail p n := by rw [hq]; exact htail_iter q n
    have hb := hB n
    have hsum := dvd_add (dvd_sub hd1 hd2) (dvd_sub hb ht)
    rw [show n + L + 1 = n + 1 + L by omega] at hsum
    obtain ⟨c, hc⟩ := hsum; exact ⟨c, by linarith⟩
  refine ⟨fun hdiv => ?_, fun hndiv => ?_⟩
  · refine ⟨hmake_per (p - 1) (by have := hp.two_le; omega) (dvd_refl _)
      (fun _ => dvd_mul_of_dvd_left hdiv _), fun M hM => (hgould_shift_dvd M hM).1⟩
  · obtain ⟨LB, hLBmin, hLBdvd⟩ := minPeriod_of_has_period bell p _ (bell_period_hall hp)
    have hcop : Nat.Coprime (p - 1) LB :=
      (coprime_pred_hall_period hp).coprime_dvd_right hLBdvd
    have hB_iter : ∀ q n : ℕ, (p : ℤ) ∣ (bell (n + LB * q) : ℤ) - (bell n : ℤ) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        intro n
        rw [Nat.mul_succ, ← add_assoc]
        have h1 := (hmod_iff _ _).mp (hLBmin.1.2 (n + LB * q))
        obtain ⟨c, hc⟩ := dvd_add h1 (ih n); exact ⟨c, by linarith⟩
    have hgper : IsModPeriod gould p ((p - 1) * LB) :=
      hmake_per ((p - 1) * LB) (Nat.mul_pos (by have := hp.two_le; omega) hLBmin.1.1)
        (dvd_mul_right _ _) fun n => dvd_mul_of_dvd_right
          (by rw [mul_comm (p - 1) LB]; exact hB_iter (p - 1) (n + 1)) _
    refine ⟨LB, hLBmin, hLBdvd, hcop, hgper, fun M hM => ?_⟩
    obtain ⟨hpm, hBm⟩ := hgould_shift_dvd M hM
    have hBperM : IsModPeriod bell p M := by
      have hge1 : ∀ k : ℕ, 1 ≤ k → (p : ℤ) ∣ (bell (k + M) : ℤ) - (bell k : ℤ) := by
        intro k hk
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
        exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (hBm n)).resolve_left hndiv
      refine ⟨hM.1, fun k => (hmod_iff _ _).mpr ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [zero_add]
        have ht1 := bell_touchard_mod hp M
        have ht0 := bell_touchard_mod hp 0
        have hpM := hge1 p hp.pos
        have h1M := hge1 1 (by omega)
        rw [add_comm M p] at ht1
        simp only [zero_add] at ht0
        obtain ⟨c, hc⟩ := dvd_sub (dvd_sub hpM h1M) (dvd_sub ht1 ht0)
        rw [add_comm 1 M] at hc
        exact ⟨c, by linarith⟩
      · exact hge1 k hkpos
    exact hcop.mul_dvd_of_dvd_of_dvd hpm (hLBmin.2 M hBperM)

/-- **Universal pure `(p^p - 1)`-periodicity of the Gould numbers**: for every prime `p` and every
`n ≥ 0`, `g_{n + p^p - 1} ≡ g_n (mod p)`. -/
theorem gould_pure_period_prime_self_pow {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    gould (n + (p ^ p - 1)) % p = gould n % p := by
  have hfact : (p - 1) * ((p ^ p - 1) / (p - 1)) = p ^ p - 1 := by
    have hgeom : (∑ j ∈ Finset.range p, p ^ j) * (p - 1) = p ^ p - 1 := by
      have h := geom_sum_mul (p : ℤ) p
      zify [hp.one_le, Nat.one_le_pow p p hp.pos]; exact h
    have hdiv := Nat.div_eq_of_eq_mul_left (show 0 < p - 1 by have := hp.two_le; omega) hgeom.symm
    rw [hdiv, mul_comm, hgeom]
  have hdvd_per : ∃ L : ℕ, IsModPeriod gould p L ∧ L ∣ p ^ p - 1 := by
    by_cases h : (p : ℤ) ∣ altFactSum p
    · exact ⟨p - 1, (gould_min_period_dichotomy hp).1 h |>.1, ⟨_, hfact.symm⟩⟩
    · obtain ⟨LB, _, hLBdvd, _, hgmin⟩ := (gould_min_period_dichotomy hp).2 h
      rcases hLBdvd with ⟨q, hq⟩
      exact ⟨(p - 1) * LB, hgmin.1, ⟨q, by rw [← hfact, hq, mul_assoc]⟩⟩
  obtain ⟨L, hL, q, hq⟩ := hdvd_per
  have hiter : ∀ k : ℕ, gould (n + L * k) % p = gould n % p := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, hL.2, ih]
  rw [hq]; exact hiter q

/-- For every odd prime `p`, the classical Bell period `(p^p - 1) / (p - 1)` is NEVER a period of
the Gould numbers `(g_n mod p)`. -/
theorem gould_not_bell_periodic_of_odd_prime {p : ℕ} (hp : Nat.Prime p) (hodd : p ≠ 2) :
    ¬ IsModPeriod gould p ((p ^ p - 1) / (p - 1)) := by
  intro hper
  have hpm : (p - 1) ∣ (p ^ p - 1) / (p - 1) := by
    by_cases h : (p : ℤ) ∣ altFactSum p
    · exact ((gould_min_period_dichotomy hp).1 h).2 _ hper
    · obtain ⟨LB, _, _, _, hgmin⟩ := (gould_min_period_dichotomy hp).2 h
      exact dvd_trans (dvd_mul_right (p - 1) LB) (hgmin.2 _ hper)
  have h1 : (p - 1) ∣ 1 := by
    have hgcd := Nat.dvd_gcd (dvd_refl (p - 1)) hpm
    rwa [(coprime_pred_hall_period hp).gcd_eq_one] at hgcd
  have := Nat.le_of_dvd one_pos h1
  have := hp.two_le
  omega

private def altFactStep (p : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | j + 1 =>
    let x := altFactStep p j
    ((x.1 + x.2) % (p : ℤ), (-(x.2 * ((j + 1 : ℕ) : ℤ))) % (p : ℤ))

private theorem altFactStep_spec (p : ℕ) : ∀ j : ℕ,
    (altFactStep p j).1 % (p : ℤ) = (altFactSum j) % (p : ℤ) ∧
      (altFactStep p j).2 % (p : ℤ) = ((-1 : ℤ) ^ j * (Nat.factorial j : ℤ)) % (p : ℤ)
  | 0 => by simp [altFactStep, altFactSum]
  | j + 1 => by
    obtain ⟨h1, h2⟩ := altFactStep_spec p j
    refine ⟨?_, ?_⟩
    · dsimp only [altFactStep]
      rw [altFactSum, Finset.sum_range_succ, ← altFactSum, Int.emod_emod,
        Int.add_emod, h1, h2, ← Int.add_emod]
    · dsimp only [altFactStep]
      rw [Int.emod_emod, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hneg1 : -((altFactStep p j).2 * ((j + 1 : ℕ) : ℤ)) =
          0 - (altFactStep p j).2 * ((j + 1 : ℕ) : ℤ) := by ring
      have hneg2 : (-1 : ℤ) ^ j * -1 * (((j + 1 : ℕ) : ℤ) * (Nat.factorial j : ℤ)) =
          0 - ((-1 : ℤ) ^ j * (Nat.factorial j : ℤ)) * ((j + 1 : ℕ) : ℤ) := by ring
      rw [hneg1, hneg2, Int.sub_emod, Int.mul_emod, h2, ← Int.mul_emod, ← Int.sub_emod]

/-- Concrete prime minimal periods of the Gould numbers (OEIS A040027) illustrating the dichotomy:
alternating-factorial collapse `per_p(g) = p - 1` at the first four OEIS A064384 primes
`p = 2, 5, 13, 37` (periods `1, 4, 12, 36`) versus full period `per_3(g) = 26 = 3^3 - 1` at
`p = 3`. -/
theorem gould_period_collapse_examples :
    IsMinModPeriod gould 2 1 ∧
      IsMinModPeriod gould 3 26 ∧
      IsMinModPeriod gould 5 4 ∧
      IsMinModPeriod gould 13 12 ∧
      IsMinModPeriod gould 37 36 := by
  have hdvd_of_step : ∀ p : ℕ, (altFactStep p p).1 % (p : ℤ) = 0 → (p : ℤ) ∣ altFactSum p :=
    fun p h => Int.dvd_of_emod_eq_zero ((altFactStep_spec p p).1.symm.trans h)
  have hprime : ∀ p : ℕ, 2 ≤ p → (∀ m : ℕ, 2 ≤ m → m * m ≤ p → p % m ≠ 0) → Nat.Prime p :=
    fun p hp2 hall => Nat.prime_def_lt'.mpr ⟨hp2, fun m hm2 _ hdvd => by
      obtain ⟨q, hq⟩ := hdvd
      by_cases hle : m * m ≤ p
      · exact hall m hm2 hle (Nat.mod_eq_zero_of_dvd ⟨q, hq⟩)
      · have hq2 : 2 ≤ q := by nlinarith
        have hqle : q * q ≤ p := by nlinarith
        exact hall q hq2 hqle (Nat.mod_eq_zero_of_dvd ⟨m, by linarith⟩)⟩
  have hp5 : Nat.Prime 5 := hprime 5 (by omega) fun m hm1 hm2 => by
    obtain rfl : m = 2 := by nlinarith
    omega
  have hp13 : Nat.Prime 13 := hprime 13 (by omega) fun m hm1 hm2 => by
    have hm3 : m ≤ 3 := by nlinarith
    rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl <;> omega
  have hp37 : Nat.Prime 37 := hprime 37 (by omega) fun m hm1 hm2 => by
    have hm6 : m ≤ 6 := by nlinarith
    rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> omega
  have h2 : IsMinModPeriod gould 2 1 :=
    (gould_min_period_dichotomy Nat.prime_two).1
      (hdvd_of_step 2 (by norm_num [altFactStep]))
  have h5 : IsMinModPeriod gould 5 4 :=
    (gould_min_period_dichotomy hp5).1
      (hdvd_of_step 5 (by norm_num [altFactStep]))
  have h13 : IsMinModPeriod gould 13 12 :=
    (gould_min_period_dichotomy hp13).1
      (hdvd_of_step 13 (by norm_num [altFactStep]))
  have h37 : IsMinModPeriod gould 37 36 :=
    (gould_min_period_dichotomy hp37).1
      (hdvd_of_step 37 (by norm_num [altFactStep]))
  have h3 : IsMinModPeriod gould 3 26 := by
    have hnd3 : ¬ ((3 : ℤ) ∣ altFactSum 3) := by
      norm_num [altFactSum, Finset.sum_range_succ, Nat.factorial]
    obtain ⟨LB, hLBmin, hLBdvd, _, hgmin⟩ :=
      (gould_min_period_dichotomy Nat.prime_three).2 hnd3
    have h13p : Nat.Prime 13 := hp13
    have hdiv : (3 ^ 3 - 1) / (3 - 1) = 13 := by norm_num
    rw [hdiv] at hLBdvd
    rcases h13p.eq_one_or_self_of_dvd LB hLBdvd with rfl | rfl
    · exfalso
      have hb12 := hLBmin.1.2 1
      norm_num [bell, Finset.sum_range_succ, Nat.stirlingSecond] at hb12
    · simpa using hgmin
  exact ⟨h2, h3, h5, h13, h37⟩

/-- **Complete unconditional resolution of OEIS A163940** (Johannes W. Meijer, Aug. 13, 2009;
three-part conjecture of Peter Bala, Jul. 23, 2013): there exists a unique triangle satisfying
Meijer's right-hand column ordinary generating functions, and for any such triangle `U`, all three
of Bala's conjectures hold: the explicit Stirling-factorial formula, the binomial row-polynomial
recurrence, and pure real-rootedness of every row polynomial. -/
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
  refine ⟨⟨T, isMeijerTriangle_T⟩, fun U hU => ?_⟩
  have hUT : U = T := funext fun n => funext fun k => eq_T_of_isMeijerTriangle hU n k
  subst hUT
  exact ⟨fun _ _ hk => bala_explicit_stirling hk,
    fun _ hn => bala_rowPoly_recurrence hn,
    bala_rowPoly_only_real_zeros⟩

end OeisA163940

end
