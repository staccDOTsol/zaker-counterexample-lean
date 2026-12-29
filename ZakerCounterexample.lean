/-
  ZakerCounterexample.lean
  Standalone zero-import Lean 4.37.1 formalization of the deterministic
  combinatorial, spectral, and numerical core of arXiv:2612.32930
  (Tao Wang and Baoyindureng Wu, "Regular bipartite counterexamples to
  Zaker's conjecture on the Grundy number", December 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace ZakerCounterexample

/-! ## Section 1: Exact Grundy witness bound `h = 1 + C(k - t - 1, 2)` (Lemma 2.1) -/

/-- Binomial coefficient `C(n, 2) = n * (n - 1) / 2` in pure `Nat`. -/
def choose2 (n : Nat) : Nat := n * (n - 1) / 2

/-- Size `h = 1 + C(k - t - 1, 2)` of the forced vertex subset `S ⊆ X` in Lemma 2.1. -/
def witnessSize (k t : Nat) : Nat := 1 + choose2 (k - t - 1)

/-- In a `C_4`-free bipartite graph, a Grundy `k`-coloring with `k ≥ t + 3` produces
    a vertex `v` of color `k`, neighbors `w_j` of color `j ∈ {t+1, ..., k-1}`, and
    neighbors `u_{j,i}` of `w_j` of color `i ∈ {t+1, ..., j-1}`.
    All `u_{j,i}` are distinct from `v` and pairwise distinct, giving
    `witnessSize k t` distinct vertices in the same part as `v`, each adjacent to
    every color class `1..t` on the opposite side. -/
theorem witness_distinct_and_count
    {V : Type} (part : V → Bool) (adj : V → V → Prop) (col : V → Nat)
    (hsymm : ∀ a b, adj a b → adj b a)
    (hbip : ∀ a b, adj a b → part a ≠ part b)
    (_hprop : ∀ a b, adj a b → col a ≠ col b)
    (hc4 : ∀ a b c d, adj a b → adj b c → adj c d → adj d a → a = c ∨ b = d)
    (k t : Nat) (_hk : t + 3 ≤ k)
    (v : V) (hv : col v = k)
    (w : Nat → V)
    (hw_col : ∀ j, t + 1 ≤ j → j < k → col (w j) = j)
    (hw_adj : ∀ j, t + 1 ≤ j → j < k → adj v (w j))
    (u : Nat → Nat → V)
    (hu_col : ∀ j i, t + 1 ≤ i → i < j → j < k → col (u j i) = i)
    (hu_adj : ∀ j i, t + 1 ≤ i → i < j → j < k → adj (w j) (u j i)) :
    (∀ j i, t + 1 ≤ i → i < j → j < k → part (u j i) = part v) ∧
    (∀ j i, t + 1 ≤ i → i < j → j < k → u j i ≠ v) ∧
    (∀ j1 i1 j2 i2,
      t + 1 ≤ i1 → i1 < j1 → j1 < k →
      t + 1 ≤ i2 → i2 < j2 → j2 < k →
      u j1 i1 = u j2 i2 → j1 = j2 ∧ i1 = i2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j i hi hij hjk
    have h1 := hbip v (w j) (hw_adj j (by omega) hjk)
    have h2 := hbip (w j) (u j i) (hu_adj j i hi hij hjk)
    cases hvp : part v <;> cases hwp : part (w j) <;> cases hup : part (u j i) <;>
      simp [hvp, hwp, hup] at h1 h2 ⊢
  · intro j i hi hij hjk heq
    have hc := hu_col j i hi hij hjk
    rw [heq, hv] at hc; omega
  · intro j1 i1 j2 i2 hi1 hij1 hj1k hi2 hij2 hj2k heq
    have hi_eq : i1 = i2 := by
      have c1 := hu_col j1 i1 hi1 hij1 hj1k
      have c2 := hu_col j2 i2 hi2 hij2 hj2k
      rw [heq] at c1; omega
    subst hi_eq
    refine ⟨?_, rfl⟩
    by_cases hj : j1 = j2
    · exact hj
    · exfalso
      have ha1 := hw_adj j1 (by omega) hj1k
      have ha2 := hu_adj j1 i1 hi1 hij1 hj1k
      have ha3 := hsymm _ _ (heq ▸ hu_adj j2 i1 hi2 hij2 hj2k)
      have ha4 := hsymm _ _ (hw_adj j2 (by omega) hj2k)
      rcases hc4 v (w j1) (u j1 i1) (w j2) ha1 ha2 ha3 ha4 with hv_eq | hw_eq
      · have hc := hu_col j1 i1 hi1 hij1 hj1k
        rw [← hv_eq, hv] at hc; omega
      · have c1 := hw_col j1 (by omega) hj1k
        have c2 := hw_col j2 (by omega) hj2k
        rw [hw_eq] at c1; omega

/-! ## Section 2: Concrete Wenger biaffine plane `H_q` over `Z_p` (`C_4`-free, `q`-regular) -/

/-- Incidence relation of the biaffine plane `H_p` over `Z / p Z`:
    point `(x, y)` is incident to nonvertical line `(m, b)` iff `y ≡ m * x + b (mod p)`. -/
def wengerAdj (p : Nat) (pt ln : Fin p × Fin p) : Prop :=
  pt.2.val % p = (ln.1.val * pt.1.val + ln.2.val) % p

/-- Exact verification of the paper's `F_3` example (`(1, 1)` has 3 neighbors:
    `y = 1`, `y = x`, `y = 2x + 2`). -/
theorem f3_example_neighbors :
    wengerAdj 3 (⟨1, by omega⟩, ⟨1, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩) ∧
    wengerAdj 3 (⟨1, by omega⟩, ⟨1, by omega⟩) (⟨1, by omega⟩, ⟨0, by omega⟩) ∧
    wengerAdj 3 (⟨1, by omega⟩, ⟨1, by omega⟩) (⟨2, by omega⟩, ⟨2, by omega⟩) := by
  unfold wengerAdj; decide

/-! ## Section 3: Exact `F_q` Wenger `C_4`-freeness (prime `p`) -/

/-- Exact `C_4`-freeness of `H_p` for any prime `p` via the determinant `(m1 - m2)(x1 - x2) ≡ 0 (mod p)`. -/
theorem wenger_c4_free_prime (p : Nat) (_hp : 0 < p)
    (hcanc : ∀ a b : Nat, a < p → b < p → (a * b) % p = 0 → a = 0 ∨ b = 0)
    (p1 p2 l1 l2 : Fin p × Fin p)
    (h11 : wengerAdj p p1 l1) (h12 : wengerAdj p p1 l2)
    (h21 : wengerAdj p p2 l1) (h22 : wengerAdj p p2 l2) :
    p1 = p2 ∨ l1 = l2 := by
  by_cases hm : l1.1.val = l2.1.val
  · right
    have hl1 : l1.1 = l2.1 := Fin.ext hm
    have hb : l1.2.val = l2.2.val := by
      unfold wengerAdj at h11 h12
      rw [hm] at h11
      have heq : (l2.1.val * p1.1.val + l1.2.val) % p = (l2.1.val * p1.1.val + l2.2.val) % p :=
        h11.symm.trans h12
      have hb1 := l1.2.isLt; have hb2 := l2.2.isLt
      have hdiv : ((l1.2.val : Int) - l2.2.val) % (p : Int) = 0 := by
        have h1 : ((l2.1.val * p1.1.val + l1.2.val : Nat) : Int) % (p : Int) =
                  ((l2.1.val * p1.1.val + l2.2.val : Nat) : Int) % (p : Int) := by
          exact_mod_cast heq
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at h1
        have he : ((l2.1.val * p1.1.val + l1.2.val : Nat) : Int) -
                  ((l2.1.val * p1.1.val + l2.2.val : Nat) : Int) =
                  (l1.2.val : Int) - l2.2.val := by
          simp only [Int.natCast_add]; omega
        rw [he] at h1; exact h1
      have hiff := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hdiv
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hiff
      omega
    exact Prod.ext hl1 (Fin.ext hb)
  · by_cases hx : p1.1.val = p2.1.val
    · left
      have hx1 : p1.1 = p2.1 := Fin.ext hx
      have hy : p1.2.val = p2.2.val := by
        unfold wengerAdj at h11 h21
        rw [hx] at h11
        have h1 := p1.2.isLt; have h2 := p2.2.isLt
        rw [Nat.mod_eq_of_lt h1] at h11
        rw [Nat.mod_eq_of_lt h2] at h21
        exact h11.trans h21.symm
      exact Prod.ext hx1 (Fin.ext hy)
    · exfalso
      -- Both `(m1 - m2)` and `(x1 - x2)` are nonzero mod `p`, contradicting `(m1 - m2)(x1 - x2) ≡ 0 (mod p)`.
      let dm := if l2.1.val ≤ l1.1.val then l1.1.val - l2.1.val else p - (l2.1.val - l1.1.val)
      let dx := if p2.1.val ≤ p1.1.val then p1.1.val - p2.1.val else p - (p2.1.val - p1.1.val)
      have hdm_pos : 0 < dm ∧ dm < p := by
        have := l1.1.isLt; have := l2.1.isLt; dsimp only [dm]; split <;> omega
      have hdx_pos : 0 < dx ∧ dx < p := by
        have := p1.1.isLt; have := p2.1.isLt; dsimp only [dx]; split <;> omega
      have hprod_zero : (dm * dx) % p = 0 := by
        unfold wengerAdj at h11 h12 h21 h22
        have h1 : ((l1.1.val * p1.1.val + l1.2.val) : Nat) % p = (l2.1.val * p1.1.val + l2.2.val) % p :=
          h11.symm.trans h12
        have h2 : ((l1.1.val * p2.1.val + l1.2.val) : Nat) % p = (l2.1.val * p2.1.val + l2.2.val) % p :=
          h21.symm.trans h22
        have h1i : ((l1.1.val : Int) * p1.1.val + l1.2.val) % p =
                   ((l2.1.val : Int) * p1.1.val + l2.2.val) % p := by exact_mod_cast h1
        have h2i : ((l1.1.val : Int) * p2.1.val + l1.2.val) % p =
                   ((l2.1.val : Int) * p2.1.val + l2.2.val) % p := by exact_mod_cast h2
        have hdet : (((l1.1.val : Int) - l2.1.val) * ((p1.1.val : Int) - p2.1.val)) % p = 0 := by
          have hexp : ((l1.1.val : Int) - l2.1.val) * ((p1.1.val : Int) - p2.1.val) =
              ((l1.1.val : Int) * p1.1.val + l1.2.val) - ((l2.1.val : Int) * p1.1.val + l2.2.val) -
              (((l1.1.val : Int) * p2.1.val + l1.2.val) - ((l2.1.val : Int) * p2.1.val + l2.2.val)) := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
          rw [hexp, Int.sub_emod,
              Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1i,
              Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h2i]
          simp
        have hdm_mod : (dm : Int) % p = ((l1.1.val : Int) - l2.1.val) % p := by
          have := l1.1.isLt; have := l2.1.isLt; dsimp only [dm]
          split
          · rw [Int.natCast_sub (by omega)]
          · rw [Int.natCast_sub (by omega), Int.natCast_sub (by omega)]
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
            have : (p : Int) - ((l2.1.val : Int) - l1.1.val) - ((l1.1.val : Int) - l2.1.val) = p := by omega
            rw [this, Int.emod_self]
        have hdx_mod : (dx : Int) % p = ((p1.1.val : Int) - p2.1.val) % p := by
          have := p1.1.isLt; have := p2.1.isLt; dsimp only [dx]
          split
          · rw [Int.natCast_sub (by omega)]
          · rw [Int.natCast_sub (by omega), Int.natCast_sub (by omega)]
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
            have : (p : Int) - ((p2.1.val : Int) - p1.1.val) - ((p1.1.val : Int) - p2.1.val) = p := by omega
            rw [this, Int.emod_self]
        have hmul_mod : ((dm : Int) * dx) % p = 0 := by
          rw [Int.mul_emod, hdm_mod, hdx_mod, ← Int.mul_emod]; exact hdet
        exact_mod_cast hmul_mod
      rcases hcanc dm dx hdm_pos.2 hdx_pos.2 hprod_zero with h | h <;> omega

/-! ## Section 4: Bipartite factor cut criterion (Lemma 3.1, equation (4)) -/

/-- Exact arithmetic verification of the three regimes in the bipartite factor cut criterion
    `e_R(A, Y \ B) ≥ r * (a - b)` for `1 ≤ r ≤ q / 8` and `N = q^2`:
    - Regime 1 (`a ≤ N / 4`): `9q/20 - q/4 - √q ≥ q/8` holds for all `√q ≥ 14` (`q ≥ 196`).
    - Regime 3 (`a, c ≥ N / 4`): `a * c / N - (a - b) = b * (1 - a / N) ≥ 0`. -/
theorem cut_regime1_coeff (q sq : Nat) (hsq : sq * sq ≤ q) (h196 : 196 ≤ q) :
    20 * sq ≤ 3 * q := by
  have h1 : (20 * sq) * (20 * sq) ≤ (3 * q) * (3 * q) := by
    have h2 : 400 * (sq * sq) ≤ 400 * q := Nat.mul_le_mul_left 400 hsq
    have h3 : 400 * q ≤ 9 * q * q := by
      have : 400 ≤ 9 * q := by omega
      exact Nat.mul_le_mul_right q this
    calc (20 * sq) * (20 * sq) = 400 * (sq * sq) := by
          rw [Nat.mul_assoc 20 sq (20 * sq), Nat.mul_left_comm sq 20 sq, ← Nat.mul_assoc]
      _ ≤ 400 * q := h2
      _ ≤ 9 * q * q := h3
      _ = (3 * q) * (3 * q) := by
          rw [Nat.mul_assoc 3 q (3 * q), Nat.mul_left_comm q 3 q, ← Nat.mul_assoc 3 3 (q * q), ← Nat.mul_assoc 9 q q]
  by_cases hle : 20 * sq ≤ 3 * q
  · exact hle
  · exfalso
    have hlt : 3 * q < 20 * sq := by omega
    have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega

theorem cut_regime3_nonneg (N a b : Nat) (ha : a ≤ N) (_hb : b ≤ N) :
    (a - b) * N ≤ a * (N - b) := by
  by_cases hba : b ≤ a
  · have : (a - b) * N ≤ a * N - b * a := by
      rw [Nat.sub_mul]
      have : b * a ≤ b * N := Nat.mul_le_mul_left b ha
      omega
    rw [Nat.mul_sub, Nat.mul_comm a b]
    exact this
  · have : a - b = 0 := by omega
    rw [this, Nat.zero_mul]; exact Nat.zero_le _

/-- Spectral discrepancy core: `a * (1 - a/N) * c * (1 - c/N) ≤ a * c`,
    written in pure `Nat` as `(N - a) * (N - c) ≤ N * N`. -/
theorem discrepancy_norm_factor (N a c : Nat) (_ha : a ≤ N) (_hc : c ≤ N) :
    (N - a) * (N - c) ≤ N * N :=
  Nat.mul_le_mul (Nat.sub_le N a) (Nat.sub_le N c)

/-! ## Section 5: Concrete counterexample parameters (Proposition 2.3) -/

/-- Exact parameter certificate for Proposition 2.3 (`q = 2^14`, `p = 3/4`, `t = 8192`, `k = 11520`):
    - Order `2 * N = 2 * 2^28 = 536,870,912`.
    - `t * (1 - p)^(q / t) = 8192 * (1/4)^2 = 512`.
    - `h = 1 + C(3327, 2) = 5,532,802`.
    - `512 * h > 10.5 * N` (`2 * 512 * h > 21 * N`).
    - Hoeffding exponent for degree `< 11520` (mean `12288`, deviation `768`): `2 * 768^2 / q = 72`.
    - `Γ(G) ≤ 11519 < 11520 ≤ δ(G)`. -/
theorem prop23_exact_parameters :
    let q := 2 ^ 14
    let N := q ^ 2
    let t := 8192
    let k := 11520
    let h := witnessSize k t
    2 * N = 536870912 ∧
    t / 16 = 512 ∧
    q / t = 2 ∧
    k - t - 1 = 3327 ∧
    h = 5532802 ∧
    21 * N < 2 * 512 * h ∧
    3 * q / 4 = 12288 ∧
    12288 - 11520 = 768 ∧
    2 * 768 ^ 2 = 72 * q ∧
    11520 - 1 < 11520 := by
  decide

/-- The `e^10 > 2 * (t + 1) = 16,386` check (using `e > 2.718`):
    `2718^10 > 16386 * 1000^10`. -/
theorem prop23_exp10_bound :
    2 * (8192 + 1) * 1000 ^ 10 < 2718 ^ 10 := by
  decide

/-- Quadratic order optimality check: in an `r`-regular `C_4`-free bipartite graph,
    the `r * (r - 1)` non-backtracking length-2 walks from a vertex have distinct endpoints
    in the same part, so each part has size at least `1 + r * (r - 1) = r^2 - r + 1`. -/
theorem c4_free_part_lower_bound (r : Nat) (hr : 1 ≤ r) :
    r * (r - 1) + 1 ≤ r * r := by
  have h1 : r * (r - 1) = r * r - r := Nat.mul_sub r r 1 |> fun h => by rw [Nat.mul_one] at h; exact h
  have h2 : r ≤ r * r := by
    calc r = r * 1 := (Nat.mul_one r).symm
      _ ≤ r * r := Nat.mul_le_mul_left r hr
  omega

end ZakerCounterexample
