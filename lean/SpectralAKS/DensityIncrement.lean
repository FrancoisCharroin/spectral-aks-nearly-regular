import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import SpectralAKS.Defs

/-!
# Step 3 (Combinatorial Density Increment, Turán, & Locked Analytic Bounds)

Formalizes:
- **Lemma 3.1 (`lemma3_1_density_increment`):** Strong induction for combinatorial-density
  increment returning a strictly nested induced subgraph chain `G = G_0 ⊃ G_1 ⊃ ... ⊃ G_k = G[U]`
  with `k ≤ ln(1/p) / ln(1+ε_0)` (strict for `k ≥ 1`), the exact product invariant
  `p_i n_i ≥ m_lb` and `(n_i - 1) p_i ≥ m_lb - 1` at **every** step `0 ≤ i ≤ k`, and the
  terminal discrete cap (3.1).
- **Turán's Theorem (`turan_indep_set`, `turan_indep_set_combDensity`):** Elementary greedy
  minimum-degree vertex deletion yielding `α(G) ≥ n / ((n-1) d(G) + 1)`.
- **Locked Analytic Bounds (`C_sp_bounds`, `a_prime_lower_bound`, `claim_x_div_log_3x`,
  `n0_implies_thm1a_hypotheses`, `n1_implies_thm1b_bounds`):** Exact rational/logarithmic
  verification of every locked constant in `AUDIT_SPRINT1_F3.md` §3.
-/

open Finset BigOperators

namespace SpectralAKS

section Lemma3_1

/-- Algebraic identity `γ_0 ^ (ln(1/p)/ln(1+ε_0)) = p ^ (ln(1/γ_0)/ln(1+ε_0))`. -/
lemma rpow_swap_log_ratio {p γ_0 ε_0 : ℝ} (hp : 0 < p) (hγ : 0 < γ_0) :
    γ_0 ^ (Real.log (1 / p) / Real.log (1 + ε_0)) =
      p ^ (Real.log (1 / γ_0) / Real.log (1 + ε_0)) := by
  rw [Real.rpow_def_of_pos hγ, Real.rpow_def_of_pos hp]
  congr 1
  rw [one_div, Real.log_inv, one_div, Real.log_inv]
  ring

/-- Algebraic identity `(1 + ε_0) ^ (ln(1/p)/ln(1+ε_0)) = 1 / p`. -/
lemma one_add_rpow_kmax {p ε_0 : ℝ} (hp : 0 < p) (hε : 0 < ε_0) :
    (1 + ε_0) ^ (Real.log (1 / p) / Real.log (1 + ε_0)) = 1 / p := by
  have h1e : 0 < 1 + ε_0 := by linarith
  have hlog_pos : 0 < Real.log (1 + ε_0) := Real.log_pos (by linarith)
  rw [Real.rpow_def_of_pos h1e]
  have hmul : Real.log (1 + ε_0) * (Real.log (1 / p) / Real.log (1 + ε_0)) = Real.log (1 / p) :=
    mul_div_cancel₀ _ hlog_pos.ne'
  rw [hmul, Real.exp_log (div_pos one_pos hp)]

/-- Exact per-step invariant helper for Lemma 3.1. -/
lemma density_step_invariant {n m : ℕ} {p γ_0 ε_0 p_i : ℝ}
    (hp : 0 < p) (hγ0 : 0 < γ_0) (hγ1 : γ_0 < 1) (hε0 : 0 < ε_0)
    (hprod_lt : (1 + ε_0) * γ_0 < 1) (i : ℕ)
    (hpi_lb : (1 + ε_0) ^ i * p ≤ p_i) (hpi_strict : 1 ≤ i → (1 + ε_0) ^ i * p < p_i)
    (hpi_le1 : p_i ≤ 1) (hni_lb : γ_0 ^ i * (n : ℝ) ≤ (m : ℝ)) :
    let k_max : ℝ := Real.log (1 / p) / Real.log (1 + ε_0)
    let m_lb : ℝ := p ^ (Real.log (1 / γ_0) / Real.log (1 + ε_0)) * (n : ℝ)
    ((i : ℝ) ≤ k_max) ∧
    (1 ≤ i → (i : ℝ) < k_max) ∧
    (m_lb ≤ (m : ℝ)) ∧
    (m_lb ≤ p_i * (m : ℝ)) ∧
    (m_lb - 1 ≤ ((m : ℝ) - 1) * p_i) := by
  intro k_max m_lb
  have h1e_pos : 0 < 1 + ε_0 := by linarith
  have hlog1e_pos : 0 < Real.log (1 + ε_0) := Real.log_pos (by linarith)
  have hpow_le : (1 + ε_0) ^ i ≤ 1 / p := by
    rw [le_div_iff₀ hp]; linarith
  have hi_le_kmax : (i : ℝ) ≤ k_max := by
    dsimp [k_max]
    rw [le_div_iff₀ hlog1e_pos]
    have hlog := Real.log_le_log (pow_pos h1e_pos i) hpow_le
    rwa [Real.log_pow] at hlog
  have hi_lt_kmax : 1 ≤ i → (i : ℝ) < k_max := by
    intro hi1
    dsimp [k_max]
    rw [lt_div_iff₀ hlog1e_pos]
    have hpow_lt : (1 + ε_0) ^ i < 1 / p := by
      rw [lt_div_iff₀ hp]; linarith [hpi_strict hi1]
    have hlog := Real.log_lt_log (pow_pos h1e_pos i) hpow_lt
    rwa [Real.log_pow] at hlog
  have hmlb_eq : m_lb = γ_0 ^ k_max * (n : ℝ) := by
    dsimp [m_lb, k_max]; rw [rpow_swap_log_ratio hp hγ0]
  have hm_ge_mlb : m_lb ≤ (m : ℝ) := by
    rw [hmlb_eq]
    have hpow : γ_0 ^ k_max ≤ γ_0 ^ (i : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1.le hi_le_kmax
    rw [Real.rpow_natCast] at hpow
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_right hpow hn0) hni_lb
  have hprod_ge : m_lb ≤ p_i * (m : ℝ) := by
    have hstep1 : p * ((1 + ε_0) * γ_0) ^ (i : ℝ) * (n : ℝ) ≤ p_i * (m : ℝ) := by
      rw [Real.rpow_natCast, mul_pow]
      have h1 : (1 + ε_0) ^ i * p * (γ_0 ^ i * (n : ℝ)) ≤ p_i * (m : ℝ) := by
        exact mul_le_mul hpi_lb hni_lb (by positivity) (le_trans (by positivity) hpi_lb)
      linarith
    have hstep2 : p * ((1 + ε_0) * γ_0) ^ k_max * (n : ℝ) ≤
        p * ((1 + ε_0) * γ_0) ^ (i : ℝ) * (n : ℝ) := by
      have hbase_pos : 0 < (1 + ε_0) * γ_0 := mul_pos h1e_pos hγ0
      have hpow := Real.rpow_le_rpow_of_exponent_ge hbase_pos hprod_lt.le hi_le_kmax
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hpow hp.le]
    have hstep3 : p * ((1 + ε_0) * γ_0) ^ k_max * (n : ℝ) = m_lb := by
      rw [Real.mul_rpow h1e_pos.le hγ0.le, one_add_rpow_kmax hp hε0, hmlb_eq]
      field_simp
    linarith
  have hprod_m1 : m_lb - 1 ≤ ((m : ℝ) - 1) * p_i := by
    have : ((m : ℝ) - 1) * p_i = p_i * (m : ℝ) - p_i := by ring
    linarith
  exact ⟨hi_le_kmax, hi_lt_kmax, hm_ge_mlb, hprod_ge, hprod_m1⟩

/-- **Lemma 3.1 (Combinatorial-Density Increment & Exact `(n_i - 1) p_i ≥ m_lb - 1` Invariant).**
Produces a step count `k ≥ 0` and a strictly nested chain `chain : Fin (k + 1) → Finset (Fin n)`
from `G_0 = univ` to `G_k = U` satisfying:
1. `k ≤ ln(1/p) / ln(1 + ε_0)` (strictly `<` if `k ≥ 1`);
2. At **every** step `j : Fin (k + 1)`: `2 ≤ |chain j|`, `γ_0^j n ≤ |chain j|`, `m_lb ≤ |chain j|`,
   `(1 + ε_0)^j p ≤ d(G[chain j])`, `m_lb ≤ d(G[chain j]) * |chain j|`, and
   `m_lb - 1 ≤ (|chain j| - 1) * d(G[chain j])`;
3. At termination `U = chain ⟨k, ...⟩`, every `S ⊆ U` with `|S| ≥ γ_0 |U|` satisfies the discrete
   cap `2 e_G(S) ≤ (1 + ε_0) d(G[U]) |S|(|S| - 1)`. -/
theorem lemma3_1_density_increment {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) {p γ_0 ε_0 : ℝ}
    (hp : 0 < p) (hγ0 : 0 < γ_0) (hγ1 : γ_0 < 1) (hε0 : 0 < ε_0)
    (hprod_lt : (1 + ε_0) * γ_0 < 1)
    (hdG : p ≤ combDensity G Finset.univ)
    (hmlb_ge : 2 / γ_0 ≤ p ^ (Real.log (1 / γ_0) / Real.log (1 + ε_0)) * (n : ℝ)) :
    let m_lb : ℝ := p ^ (Real.log (1 / γ_0) / Real.log (1 + ε_0)) * (n : ℝ)
    ∃ (k : ℕ) (chain : Fin (k + 1) → Finset (Fin n)),
      chain 0 = Finset.univ ∧
      (∀ j : Fin k, chain j.succ ⊂ chain j.castSucc) ∧
      ((k : ℝ) ≤ Real.log (1 / p) / Real.log (1 + ε_0)) ∧
      (1 ≤ k → (k : ℝ) < Real.log (1 / p) / Real.log (1 + ε_0)) ∧
      (∀ j : Fin (k + 1),
        2 ≤ (chain j).card ∧
        γ_0 ^ j.val * (n : ℝ) ≤ ((chain j).card : ℝ) ∧
        m_lb ≤ ((chain j).card : ℝ) ∧
        (1 + ε_0) ^ j.val * p ≤ combDensity G (chain j) ∧
        m_lb ≤ combDensity G (chain j) * ((chain j).card : ℝ) ∧
        m_lb - 1 ≤ (((chain j).card : ℝ) - 1) * combDensity G (chain j)) ∧
      (∀ S : Finset (Fin n), S ⊆ chain ⟨k, Nat.lt_succ_self k⟩ →
        γ_0 * ((chain ⟨k, Nat.lt_succ_self k⟩).card : ℝ) ≤ (S.card : ℝ) →
        (doubleEdgeCount G S : ℝ) ≤
          (1 + ε_0) * combDensity G (chain ⟨k, Nat.lt_succ_self k⟩) *
            ((S.card : ℝ) * ((S.card : ℝ) - 1))) := by
  classical
  intro m_lb
  have hp1 : p ≤ 1 := le_trans hdG (combDensity_le_one G Finset.univ (by simpa using hn))
  -- Strong induction on the cardinality of the current vertex set U₀ at step index i
  have hind : ∀ c : ℕ, ∀ (i : ℕ) (U₀ : Finset (Fin n)),
      U₀.card = c → 2 ≤ U₀.card →
      γ_0 ^ i * (n : ℝ) ≤ (U₀.card : ℝ) →
      (1 + ε_0) ^ i * p ≤ combDensity G U₀ →
      (1 ≤ i → (1 + ε_0) ^ i * p < combDensity G U₀) →
      ∃ (r : ℕ) (ch : Fin (r + 1) → Finset (Fin n)),
        ch 0 = U₀ ∧
        (∀ j : Fin r, ch j.succ ⊂ ch j.castSucc) ∧
        (((i + r : ℕ) : ℝ) ≤ Real.log (1 / p) / Real.log (1 + ε_0)) ∧
        (1 ≤ i + r → ((i + r : ℕ) : ℝ) < Real.log (1 / p) / Real.log (1 + ε_0)) ∧
        (∀ j : Fin (r + 1),
          2 ≤ (ch j).card ∧
          γ_0 ^ (i + j.val) * (n : ℝ) ≤ ((ch j).card : ℝ) ∧
          m_lb ≤ ((ch j).card : ℝ) ∧
          (1 + ε_0) ^ (i + j.val) * p ≤ combDensity G (ch j) ∧
          m_lb ≤ combDensity G (ch j) * ((ch j).card : ℝ) ∧
          m_lb - 1 ≤ (((ch j).card : ℝ) - 1) * combDensity G (ch j)) ∧
        (∀ S : Finset (Fin n), S ⊆ ch ⟨r, Nat.lt_succ_self r⟩ →
          γ_0 * ((ch ⟨r, Nat.lt_succ_self r⟩).card : ℝ) ≤ (S.card : ℝ) →
          (doubleEdgeCount G S : ℝ) ≤
            (1 + ε_0) * combDensity G (ch ⟨r, Nat.lt_succ_self r⟩) *
              ((S.card : ℝ) * ((S.card : ℝ) - 1))) := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro i U₀ hc hU₀_ge2 hU₀_size hU₀_dens hU₀_strict
      have hU₀_le1 : combDensity G U₀ ≤ 1 := combDensity_le_one G U₀ hU₀_ge2
      have hinv₀ := density_step_invariant hp hγ0 hγ1 hε0 hprod_lt i
        hU₀_dens hU₀_strict hU₀_le1 hU₀_size
      by_cases hcap : ∀ S : Finset (Fin n), S ⊆ U₀ →
          γ_0 * (U₀.card : ℝ) ≤ (S.card : ℝ) →
          (doubleEdgeCount G S : ℝ) ≤
            (1 + ε_0) * combDensity G U₀ * ((S.card : ℝ) * ((S.card : ℝ) - 1))
      · -- Terminate with r = 0
        refine ⟨0, fun _ => U₀, rfl, fun j => Fin.elim0 j,
          by simpa using hinv₀.1, by simpa using hinv₀.2.1, ?_, hcap⟩
        intro j
        have hj0 : j.val = 0 := by omega
        rw [hj0, add_zero]
        exact ⟨hU₀_ge2, hU₀_size, hinv₀.2.2.1, hU₀_dens, hinv₀.2.2.2.1, hinv₀.2.2.2.2⟩
      · -- Density increment step: find S ⊆ U₀ violating the discrete cap
        push Not at hcap
        rcases hcap with ⟨S, hSU, hS_size, hS_viol⟩
        have hU₀_mlb : 2 / γ_0 ≤ (U₀.card : ℝ) := le_trans hmlb_ge hinv₀.2.2.1
        have hS_ge2_r : (2 : ℝ) ≤ (S.card : ℝ) := by
          have h1 : 2 ≤ γ_0 * (U₀.card : ℝ) := by
            have := mul_le_mul_of_nonneg_left hU₀_mlb hγ0.le
            rwa [mul_div_cancel₀ _ hγ0.ne'] at this
          linarith
        have hS_ge2 : 2 ≤ S.card := by exact_mod_cast hS_ge2_r
        have hS_den_pos : 0 < (S.card : ℝ) * ((S.card : ℝ) - 1) := by
          have : (1 : ℝ) ≤ (S.card : ℝ) - 1 := by linarith
          positivity
        have hS_dens_gt : (1 + ε_0) * combDensity G U₀ < combDensity G S := by
          unfold combDensity
          exact (lt_div_iff₀ hS_den_pos).mpr hS_viol
        have hU₀_dens_pos : 0 < combDensity G U₀ := lt_of_lt_of_le (by positivity) hU₀_dens
        have hS_ne_U₀ : S ≠ U₀ := by
          intro heq
          subst heq
          nlinarith
        have hS_ssub : S ⊂ U₀ := Finset.ssubset_iff_subset_ne.mpr ⟨hSU, hS_ne_U₀⟩
        have hS_card_lt : S.card < c := by
          rw [← hc]; exact Finset.card_lt_card hS_ssub
        have hS_size_i1 : γ_0 ^ (i + 1) * (n : ℝ) ≤ (S.card : ℝ) := by
          calc γ_0 ^ (i + 1) * (n : ℝ) = γ_0 * (γ_0 ^ i * (n : ℝ)) := by rw [pow_succ]; ring
            _ ≤ γ_0 * (U₀.card : ℝ) := mul_le_mul_of_nonneg_left hU₀_size hγ0.le
            _ ≤ (S.card : ℝ) := hS_size
        have hS_dens_i1 : (1 + ε_0) ^ (i + 1) * p < combDensity G S := by
          calc (1 + ε_0) ^ (i + 1) * p = (1 + ε_0) * ((1 + ε_0) ^ i * p) := by rw [pow_succ]; ring
            _ ≤ (1 + ε_0) * combDensity G U₀ := mul_le_mul_of_nonneg_left hU₀_dens (by linarith)
            _ < combDensity G S := hS_dens_gt
        rcases ih S.card hS_card_lt (i + 1) S rfl hS_ge2 hS_size_i1 hS_dens_i1.le
            (fun _ => hS_dens_i1) with
          ⟨r', ch', hch'_0, hch'_sub, hk_le, hk_lt, hch'_inv, hch'_cap⟩
        -- Prepend U₀ to ch'
        let ch : Fin (r' + 1 + 1) → Finset (Fin n) := Fin.cons U₀ ch'
        refine ⟨r' + 1, ch, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [ch, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, hch'_0]
            exact hS_ssub
          · simp only [ch, Fin.cons_succ, Fin.castSucc_succ]
            exact hch'_sub j'
        · have heq : i + (r' + 1) = (i + 1) + r' := by omega
          rw [heq]; exact hk_le
        · intro h1
          have heq : i + (r' + 1) = (i + 1) + r' := by omega
          rw [heq]; exact hk_lt (by omega)
        · intro j
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [ch, Fin.cons_zero, Fin.val_zero, add_zero]
            exact ⟨hU₀_ge2, hU₀_size, hinv₀.2.2.1, hU₀_dens, hinv₀.2.2.2.1, hinv₀.2.2.2.2⟩
          · simp only [ch, Fin.cons_succ, Fin.val_succ]
            have heq : i + (j'.val + 1) = (i + 1) + j'.val := by omega
            rw [heq]
            exact hch'_inv j'
        · have hlast : ch ⟨r' + 1, Nat.lt_succ_self (r' + 1)⟩ =
              ch' ⟨r', Nat.lt_succ_self r'⟩ := rfl
          rw [hlast]
          exact hch'_cap
  rcases hind n 0 Finset.univ (by rw [Finset.card_univ, Fintype.card_fin])
      (by simpa using hn) (by simp) (by simpa using hdG) (fun h => by omega) with
    ⟨k, ch, h0, hsub, hkle, hklt, hinv, hcap⟩
  refine ⟨k, ch, h0, hsub, by simpa using hkle, by simpa using hklt, ?_, hcap⟩
  intro j
  simpa using hinv j

end Lemma3_1

section Turan

/-- **Turán's Theorem (Induced Subset Form).**
Every subset `U` contains an independent set `I ⊆ U` with `|U|^2 ≤ |I| * (2 e_G(U) + |U|)`.
Proved by greedy minimum-degree vertex deletion and the exact square identity
`((2 e + |U|) - |U|(d + 1))^2 ≥ 0`. -/
theorem turan_indep_set_subset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) :
    ∃ I : Finset (Fin n), I ⊆ U ∧ IsIndepSet G I ∧
      (U.card : ℝ) ^ 2 ≤ (I.card : ℝ) * ((doubleEdgeCount G U : ℝ) + (U.card : ℝ)) := by
  classical
  have hind : ∀ c : ℕ, ∀ U : Finset (Fin n), U.card = c →
      ∃ I : Finset (Fin n), I ⊆ U ∧ IsIndepSet G I ∧
        (U.card : ℝ) ^ 2 ≤ (I.card : ℝ) * ((doubleEdgeCount G U : ℝ) + (U.card : ℝ)) := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro U hcard
      by_cases hemp : U = ∅
      · subst hemp
        refine ⟨∅, Finset.Subset.refl _, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
      · have hne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        -- Pick vertex v ∈ U minimizing degIn G U
        rcases Finset.exists_min_image U (fun u => degIn G U u) hne with ⟨v, hvU, hv_min⟩
        let d : ℕ := degIn G U v
        let Ncl : Finset (Fin n) := insert v (U.filter (fun u => G.Adj v u))
        have hNcl_sub : Ncl ⊆ U := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huF
          · exact hvU
          · exact (Finset.mem_filter.mp huF).1
        have hv_not_filt : v ∉ U.filter (fun u => G.Adj v u) :=
          fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
        have hNcl_card : Ncl.card = d + 1 := by
          dsimp [Ncl, d, degIn]
          rw [Finset.card_insert_of_notMem hv_not_filt]
        let U' : Finset (Fin n) := U \ Ncl
        have hU'_sub : U' ⊆ U := Finset.sdiff_subset
        have hU'_card : U'.card = U.card - (d + 1) := by
          rw [Finset.card_sdiff_of_subset hNcl_sub, hNcl_card]
        have hNcl_le : d + 1 ≤ U.card := by
          rw [← hNcl_card]; exact Finset.card_le_card hNcl_sub
        have hU'_lt : U'.card < c := by omega
        -- Edge deletion bound: 2 e(U) ≥ 2 e(U') + d * (d + 1)
        have hedge_drop : doubleEdgeCount G U' + d * (d + 1) ≤ doubleEdgeCount G U := by
          have hsplit : doubleEdgeCount G U =
              (∑ u ∈ U', degIn G U u) + (∑ u ∈ Ncl, degIn G U u) := by
            unfold doubleEdgeCount
            rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hNcl_sub]
          have h1 : doubleEdgeCount G U' ≤ ∑ u ∈ U', degIn G U u :=
            Finset.sum_le_sum (fun u _ => degIn_mono G hU'_sub u)
          have h2 : d * (d + 1) ≤ ∑ u ∈ Ncl, degIn G U u := by
            calc d * (d + 1) = ∑ _u ∈ Ncl, d := by
                  rw [Finset.sum_const, hNcl_card, smul_eq_mul, mul_comm]
              _ ≤ ∑ u ∈ Ncl, degIn G U u :=
                  Finset.sum_le_sum (fun u hu => hv_min u (hNcl_sub hu))
          omega
        -- Apply induction hypothesis to U'
        rcases ih U'.card hU'_lt U' rfl with ⟨I', hI'_sub, hI'_ind, hI'_card⟩
        have hv_not_I' : v ∉ I' := fun h =>
          (Finset.mem_sdiff.mp (hI'_sub h)).2 (Finset.mem_insert_self v _)
        let I : Finset (Fin n) := insert v I'
        refine ⟨I, ?_, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huI'
          · exact hvU
          · exact hU'_sub (hI'_sub huI')
        · intro a ha b hb hadj
          rcases Finset.mem_insert.mp ha with rfl | haI'
          · rcases Finset.mem_insert.mp hb with rfl | hbI'
            · exact G.loopless.irrefl _ hadj
            · have hbU' := hI'_sub hbI'
              exact (Finset.mem_sdiff.mp hbU').2
                (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hU'_sub hbU', hadj⟩))
          · rcases Finset.mem_insert.mp hb with rfl | hbI'
            · have haU' := hI'_sub haI'
              exact (Finset.mem_sdiff.mp haU').2
                (Finset.mem_insert_of_mem
                  (Finset.mem_filter.mpr ⟨hU'_sub haU', (G.adj_comm _ _).mp hadj⟩))
            · exact hI'_ind a haI' b hbI' hadj
        · -- Core algebraic square identity: (D - |U| * s)^2 ≥ 0
          have hI_card : (I.card : ℝ) = (I'.card : ℝ) + 1 := by
            dsimp [I]; rw [Finset.card_insert_of_notMem hv_not_I', Nat.cast_add, Nat.cast_one]
          set D : ℝ := (doubleEdgeCount G U : ℝ) + (U.card : ℝ)
          set D' : ℝ := (doubleEdgeCount G U' : ℝ) + (U'.card : ℝ)
          set s : ℝ := (d : ℝ) + 1
          have hU'_r : (U'.card : ℝ) = (U.card : ℝ) - s := by
            rw [hU'_card, Nat.cast_sub hNcl_le, Nat.cast_add, Nat.cast_one]
          have hD'_le : D' ≤ D - s ^ 2 := by
            have hdrop_r : (doubleEdgeCount G U' : ℝ) + (d : ℝ) * ((d : ℝ) + 1) ≤
                (doubleEdgeCount G U : ℝ) := by exact_mod_cast hedge_drop
            dsimp [D', D, s]; linarith
          have hD_pos : 0 < D := by
            have : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hne.card_pos
            have : (0 : ℝ) ≤ (doubleEdgeCount G U : ℝ) := Nat.cast_nonneg _
            dsimp [D]; linarith
          rcases Nat.eq_zero_or_pos U'.card with h0 | hU'_pos
          · -- U' = ∅ → |U| = s, D ≥ |U| * s = s^2, |I| ≥ 1
            have hUs : (U.card : ℝ) = s := by
              have : (U'.card : ℝ) = 0 := by exact_mod_cast h0
              linarith
            have hD_ge : s ^ 2 ≤ D := by
              have h1 : 0 ≤ D' := by dsimp [D']; positivity
              linarith
            have hI1 : (1 : ℝ) ≤ (I.card : ℝ) := by
              rw [hI_card]; linarith [Nat.cast_nonneg (α := ℝ) I'.card]
            rw [hUs]; nlinarith
          · -- U' nonempty → D' > 0
            have hD'_pos : 0 < D' := by
              have : (0 : ℝ) < (U'.card : ℝ) := by exact_mod_cast hU'_pos
              have : (0 : ℝ) ≤ (doubleEdgeCount G U' : ℝ) := Nat.cast_nonneg _
              dsimp [D']; linarith
            -- From hI'_card: ((|U| - s)^2) ≤ |I'| * D' ≤ |I'| * (D - s^2)
            have hI'_bound : ((U.card : ℝ) - s) ^ 2 ≤ (I'.card : ℝ) * (D - s ^ 2) := by
              rw [← hU'_r]
              exact le_trans hI'_card
                (mul_le_mul_of_nonneg_left hD'_le (Nat.cast_nonneg _))
            have hDs2_pos : 0 < D - s ^ 2 := lt_of_lt_of_le hD'_pos hD'_le
            -- Multiply (|I'| + 1) * D ≥ |U|^2 by (D - s^2) > 0:
            -- ((|I'| * (D - s^2)) + (D - s^2)) * D ≥ ((|U| - s)^2 + (D - s^2)) * D
            -- = |U|^2 * (D - s^2) + (D - |U| * s)^2 ≥ |U|^2 * (D - s^2)!
            have hkey : (U.card : ℝ) ^ 2 * (D - s ^ 2) ≤
                ((I'.card : ℝ) + 1) * D * (D - s ^ 2) := by
              have hsq : 0 ≤ (D - (U.card : ℝ) * s) ^ 2 := sq_nonneg _
              nlinarith
            rw [hI_card]
            nlinarith
  exact hind U.card U rfl

/-- **Turán's Theorem (Combinatorial-Density Form on `Fin n`).**
For any simple graph `G` on `n ≥ 2` vertices, there exists an independent set `I` with
`|I| ≥ n / ((n - 1) d(G) + 1)`. -/
theorem turan_indep_set {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) :
    ∃ I : Finset (Fin n), IsIndepSet G I ∧
      (n : ℝ) / (((n : ℝ) - 1) * combDensity G Finset.univ + 1) ≤ (I.card : ℝ) := by
  rcases turan_indep_set_subset G Finset.univ with ⟨I, _, hI_ind, hI_bound⟩
  refine ⟨I, hI_ind, ?_⟩
  rw [Finset.card_univ, Fintype.card_fin] at hI_bound
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hden_eq : (doubleEdgeCount G Finset.univ : ℝ) + (n : ℝ) =
      (n : ℝ) * (((n : ℝ) - 1) * combDensity G Finset.univ + 1) := by
    unfold combDensity
    rw [Finset.card_univ, Fintype.card_fin]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp
  have hden_pos : 0 < ((n : ℝ) - 1) * combDensity G Finset.univ + 1 := by
    have hd0 := combDensity_nonneg G Finset.univ (by simpa using hn)
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith
  rw [hden_eq] at hI_bound
  rw [div_le_iff₀ hden_pos]
  nlinarith

end Turan

section LockedAnalyticBounds

/-- Elementary rational upper bound `e < 30 / 11` (from Mathlib's `Real.exp_one_lt_d9`). -/
lemma exp_one_lt_30_div_11 : Real.exp 1 < 30 / 11 := by
  have h := Real.exp_one_lt_d9
  linarith

/-- Helper: `log (1 + x) ≥ x / (1 + x)` for all `x > 0`. -/
lemma div_one_add_le_log_one_add {x : ℝ} (hx : 0 < x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hid : -(1 + x)⁻¹ + 1 = x / (1 + x) := by field_simp; ring
  linarith

/-- Helper: `C_sp ε` matches the Lemma 3.1 exponent `ln(1/γ_0) / ln(1 + ε_0)`. -/
lemma C_sp_eq_gamma0_eps0 {ε : ℝ} (hε0 : 0 < ε) :
    Real.log (1 / (1 / (12 * Real.sqrt 2) * Real.sqrt ε)) / Real.log (1 + 3 / 128 * ε) = C_sp ε := by
  unfold C_sp
  congr 2
  field_simp

/-- **Locked Universal Bounds on `C_sp(ε)` (`AUDIT_SPRINT1_F3.md` §3.1).**
For every `ε ∈ (0, 1]`:
`100 < (128 / 3) ln(12√2) < C_sp(ε) ≤ (131 / 3) ln(17/√ε) / ε < 44 ln(17/√ε) / ε`. -/
theorem C_sp_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    100 < 128 * Real.log (12 * Real.sqrt 2) / 3 ∧
    128 * Real.log (12 * Real.sqrt 2) / 3 < C_sp ε ∧
    C_sp ε ≤ 131 / 3 * (Real.log (17 / Real.sqrt ε) / ε) ∧
    131 / 3 * (Real.log (17 / Real.sqrt ε) / ε) < 44 * Real.log (17 / Real.sqrt ε) / ε := by
  have hsq2_lo : (1.4142 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2_hi : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h12sq2_lt17 : 12 * Real.sqrt 2 < 17 := by linarith
  have h12sq2_pos : 0 < 12 * Real.sqrt 2 := by positivity
  -- (1) 5/2 < log(12√2), since e^5 < (30/11)^5 < 288 = (12√2)^2
  have hlog12_gt : (5 / 2 : ℝ) < Real.log (12 * Real.sqrt 2) := by
    rw [← Real.exp_lt_exp, Real.exp_log h12sq2_pos]
    have hsq : Real.exp (5 / 2 : ℝ) ^ 2 < (12 * Real.sqrt 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h5 : (2 : ℕ) * (5 / 2 : ℝ) = 5 := by norm_num
      rw [h5]
      have he5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he5, mul_pow, Real.sq_sqrt (by norm_num)]
      have hlt : Real.exp 1 ^ 5 < (30 / 11 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
      have hnum : (30 / 11 : ℝ) ^ 5 < 12 ^ 2 * 2 := by norm_num
      linarith
    nlinarith [Real.exp_pos (5 / 2 : ℝ)]
  have hb1 : 100 < 128 * Real.log (12 * Real.sqrt 2) / 3 := by linarith
  -- (2) (128/3) log(12√2) < C_sp ε
  have hden_pos : 0 < Real.log (1 + 3 / 128 * ε) := Real.log_pos (by linarith)
  have hden_lt : Real.log (1 + 3 / 128 * ε) < 3 / 128 * ε := by
    have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + 3 / 128 * ε) (by linarith)
    linarith
  have hsqε_le1 : Real.sqrt ε ≤ 1 := by
    calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
      _ = 1 := Real.sqrt_one
  have hnum_ge : Real.log (12 * Real.sqrt 2) ≤ Real.log (12 * Real.sqrt 2 / Real.sqrt ε) :=
    Real.log_le_log h12sq2_pos (by rw [le_div_iff₀ (Real.sqrt_pos.mpr hε0)]; nlinarith)
  have hb2 : 128 * Real.log (12 * Real.sqrt 2) / 3 < C_sp ε := by
    unfold C_sp
    have h1 : 128 * Real.log (12 * Real.sqrt 2) / 3 = Real.log (12 * Real.sqrt 2) / (3 / 128) := by
      ring
    rw [h1, div_lt_div_iff₀ (by norm_num) hden_pos]
    have hden_lt' : Real.log (1 + 3 / 128 * ε) < 3 / 128 := by nlinarith
    nlinarith
  -- (3) C_sp ε ≤ (131/3) log(17/√ε) / ε
  have hnum_lt : Real.log (12 * Real.sqrt 2 / Real.sqrt ε) < Real.log (17 / Real.sqrt ε) :=
    Real.log_lt_log (by positivity) (div_lt_div_of_pos_right h12sq2_lt17 (Real.sqrt_pos.mpr hε0))
  have hden_ge : 3 / 131 * ε ≤ Real.log (1 + 3 / 128 * ε) := by
    have h1 := div_one_add_le_log_one_add (by positivity : 0 < 3 / 128 * ε)
    have h2 : 3 / 131 * ε ≤ (3 / 128 * ε) / (1 + 3 / 128 * ε) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hlog17_pos : 0 < Real.log (17 / Real.sqrt ε) := by
    refine Real.log_pos ?_
    rw [one_lt_div (Real.sqrt_pos.mpr hε0)]; linarith
  have hb3 : C_sp ε ≤ 131 / 3 * (Real.log (17 / Real.sqrt ε) / ε) := by
    unfold C_sp
    have h1 : 131 / 3 * (Real.log (17 / Real.sqrt ε) / ε) =
        Real.log (17 / Real.sqrt ε) / (3 / 131 * ε) := by field_simp
    rw [h1, div_le_div_iff₀ hden_pos (by positivity)]
    nlinarith
  have hb4 : 131 / 3 * (Real.log (17 / Real.sqrt ε) / ε) < 44 * Real.log (17 / Real.sqrt ε) / ε := by
    have hpos : 0 < Real.log (17 / Real.sqrt ε) / ε := div_pos hlog17_pos hε0
    have hlhs : 131 / 3 * (Real.log (17 / Real.sqrt ε) / ε) =
        (131 / 3 : ℝ) * (Real.log (17 / Real.sqrt ε) / ε) := rfl
    have hrhs : 44 * Real.log (17 / Real.sqrt ε) / ε =
        44 * (Real.log (17 / Real.sqrt ε) / ε) := by ring
    rw [hrhs]; nlinarith
  exact ⟨hb1, hb2, hb3, hb4⟩

/-- **Locked Lower Bound on `a'(ε, β)` (`AUDIT_SPRINT1_F3.md` §3.1).** -/
theorem a_prime_lower_bound {ε β : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) :
    β * ε / (66 * Real.log (17 / Real.sqrt ε)) < a_prime ε β := by
  have hc := C_sp_bounds hε0 hε1
  have hC_pos : 0 < C_sp ε := by linarith [hc.1, hc.2.1]
  have hC_lt : C_sp ε < 44 * Real.log (17 / Real.sqrt ε) / ε := lt_of_le_of_lt hc.2.2.1 hc.2.2.2
  have hlog17_pos : 0 < Real.log (17 / Real.sqrt ε) := by
    refine Real.log_pos ?_
    rw [one_lt_div (Real.sqrt_pos.mpr hε0)]
    have : Real.sqrt ε ≤ 1 := by
      calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
        _ = 1 := Real.sqrt_one
    linarith
  unfold a_prime
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hmul : 3 * C_sp ε < 3 * (44 * Real.log (17 / Real.sqrt ε) / ε) := by linarith
  have h1 : β * ε * (3 * C_sp ε) < β * ε * (3 * (44 * Real.log (17 / Real.sqrt ε) / ε)) :=
    mul_lt_mul_of_pos_left hmul (mul_pos hβ0 hε0)
  have hrhs : β * ε * (3 * (44 * Real.log (17 / Real.sqrt ε) / ε)) =
      2 * β * (66 * Real.log (17 / Real.sqrt ε)) := by field_simp; ring
  linarith

/-- **Elementary `x / ln(3x)` Inversion Claim (`PROOFS_SPECTRAL_AKS.md` L365).**
For every `M ≥ 1` and every `x ≥ 2 M ln(6 M)`, we have `M < x / ln(3 x)`. -/
theorem claim_x_div_log_3x {M x : ℝ} (hM : 1 ≤ M) (hx : 2 * M * Real.log (6 * M) ≤ x) :
    M < x / Real.log (3 * x) := by
  have h6M_gt_e : Real.exp 1 < 6 * M := by
    have := exp_one_lt_30_div_11; linarith
  have hy_gt1 : 1 < Real.log (6 * M) := by
    have h := Real.log_lt_log (Real.exp_pos 1) h6M_gt_e
    rwa [Real.log_exp] at h
  set y : ℝ := Real.log (6 * M)
  set x₀ : ℝ := 2 * M * y
  have hx₀_gt2 : 2 < x₀ := by dsimp [x₀]; nlinarith
  -- Monotonicity of f(t) = t / log(3 t) on [x₀, ∞) (since 3 t ≥ 6 > e → log(3 t) > 1)
  let f : ℝ → ℝ := fun t => t / Real.log (3 * t)
  have hf_deriv : ∀ t ≥ x₀, HasDerivAt f ((Real.log (3 * t) - 1) / (Real.log (3 * t)) ^ 2) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have h3t_gt_e : Real.exp 1 < 3 * t := by
      have := exp_one_lt_30_div_11; linarith
    have hlog3t_gt1 : 1 < Real.log (3 * t) := by
      have h := Real.log_lt_log (Real.exp_pos 1) h3t_gt_e
      rwa [Real.log_exp] at h
    have h3 : HasDerivAt (fun u : ℝ => 3 * u) 3 t := by
      simpa using (hasDerivAt_id t).const_mul 3
    have hlog : HasDerivAt (fun u : ℝ => Real.log (3 * u)) (3 / (3 * t)) t :=
      h3.log (by positivity)
    have hq : HasDerivAt f
        ((1 * Real.log (3 * t) - t * (3 / (3 * t))) / Real.log (3 * t) ^ 2) t :=
      (hasDerivAt_id t).fun_div hlog (by linarith)
    refine hq.congr_deriv ?_
    have hcancel : t * (3 / (3 * t)) = 1 := by field_simp [ht_pos.ne']
    rw [one_mul, hcancel]
  have hmono : MonotoneOn f (Set.Ici x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x₀) ?_ ?_ ?_
    · intro t ht; exact (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : x₀ ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      exact (hf_deriv t ht').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : x₀ ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      rw [(hf_deriv t ht').deriv]
      have h3t_gt_e : Real.exp 1 < 3 * t := by
        have := exp_one_lt_30_div_11; linarith
      have hlog3t_gt1 : 1 < Real.log (3 * t) := by
        have h := Real.log_lt_log (Real.exp_pos 1) h3t_gt_e
        rwa [Real.log_exp] at h
      exact div_nonneg (by linarith) (sq_nonneg _)
  have hf_le : f x₀ ≤ f x := hmono (Set.mem_Ici.mpr (le_refl x₀)) hx hx
  -- Strict inequality at x₀: log(3 x₀) = y + log y < 2 y
  have hlogy_lt : Real.log y < y := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
    linarith
  have hlog3x0 : Real.log (3 * x₀) < 2 * y := by
    have hmul : 3 * x₀ = (6 * M) * y := by dsimp [x₀]; ring
    rw [hmul, Real.log_mul (by positivity) (by positivity)]
    dsimp [y]; linarith
  have hlog3x0_pos : 0 < Real.log (3 * x₀) := by
    refine Real.log_pos ?_; linarith
  have hfx0_gt : M < f x₀ := by
    dsimp [f, x₀]
    rw [lt_div_iff₀ hlog3x0_pos]
    nlinarith
  exact lt_of_lt_of_le hfx0_gt hf_le

/-- Helper: `10 < ln(39120)`. -/
lemma ten_lt_log_39120 : (10 : ℝ) < Real.log 39120 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h10]
  have h1 : Real.exp 1 ^ 10 < (30 / 11 : ℝ) ^ 10 :=
    pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
  have h2 : (30 / 11 : ℝ) ^ 10 < 39120 := by norm_num
  linarith

/-- Helper: `35 / 3 < ln(156480)` (giving `52160 * ln(156480) > 600000`). -/
lemma log_156480_gt : (35 / 3 : ℝ) < Real.log 156480 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  have h3 : Real.exp (35 / 3 : ℝ) ^ 3 < 156480 ^ 3 := by
    rw [← Real.exp_nat_mul]
    have h35 : (3 : ℕ) * (35 / 3 : ℝ) = 35 := by norm_num
    rw [h35]
    have he35 : Real.exp 35 = Real.exp 1 ^ 35 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he35]
    have h1 : Real.exp 1 ^ 35 < (30 / 11 : ℝ) ^ 35 :=
      pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
    have h2 : (30 / 11 : ℝ) ^ 35 < (156480 : ℝ) ^ 3 := by norm_num
    linarith
  nlinarith [Real.exp_pos (35 / 3 : ℝ), sq_nonneg (Real.exp (35 / 3 : ℝ) - 156480)]

/-- Helper: `53 / 4 < ln(600000)`. -/
lemma log_600000_gt : (53 / 4 : ℝ) < Real.log 600000 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  have h4 : Real.exp (53 / 4 : ℝ) ^ 4 < 600000 ^ 4 := by
    rw [← Real.exp_nat_mul]
    have h53 : (4 : ℕ) * (53 / 4 : ℝ) = 53 := by norm_num
    rw [h53]
    have he53 : Real.exp 53 = Real.exp 1 ^ 53 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he53]
    have h1 : Real.exp 1 ^ 53 < (30 / 11 : ℝ) ^ 53 :=
      pow_lt_pow_left₀ exp_one_lt_30_div_11 (Real.exp_pos 1).le (by norm_num)
    have h2 : (30 / 11 : ℝ) ^ 53 < (600000 : ℝ) ^ 4 := by norm_num
    linarith
  have hsq : Real.exp (53 / 4 : ℝ) ^ 2 < 600000 ^ 2 := by
    nlinarith [sq_nonneg (Real.exp (53 / 4 : ℝ) ^ 2 - 600000 ^ 2), Real.exp_pos (53 / 4 : ℝ)]
  nlinarith [Real.exp_pos (53 / 4 : ℝ)]

/-- **Theorem 1(a) `n_0(p, ε, β)` Sufficiency (`PROOFS_SPECTRAL_AKS.md` L381–386).** -/
theorem n0_implies_thm1a_hypotheses {p ε β n_r : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β)
    (hn : n0 p ε β ≤ n_r) :
    let m_lb : ℝ := p ^ C_sp ε * n_r
    2 ≤ n_r ∧
    m0 ε ≤ m_lb ∧
    n_r ^ (1 - β) ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) * (m_lb - 1) ∧
    3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * n_r + 1) ≤ m_lb - 1 := by
  intro m_lb
  have hC := C_sp_bounds hε0 hε1
  have hC_pos : 0 < C_sp ε := by linarith [hC.1, hC.2.1]
  set Pfac : ℝ := p ^ C_sp ε
  have hPfac_pos : 0 < Pfac := Real.rpow_pos_of_pos hp0 _
  have hPfac_le1 : Pfac ≤ 1 := Real.rpow_le_one hp0.le hp1 hC_pos.le
  have hε32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
  have hε52_pos : 0 < ε ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
  have hε52_le1 : ε ^ ((5 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
  set M : ℝ := 6520 / (ε ^ ((5 : ℝ) / 2) * Pfac)
  have hM_ge : 6520 ≤ M := by
    dsimp [M]
    rw [le_div_iff₀ (mul_pos hε52_pos hPfac_pos)]
    have : ε ^ ((5 : ℝ) / 2) * Pfac ≤ 1 := mul_le_one₀ hε52_le1 hPfac_pos.le hPfac_le1
    nlinarith
  have hn_ge_pow : (680 / (ε ^ ((3 : ℝ) / 2) * Pfac)) ^ (1 / β) ≤ n_r :=
    le_trans (le_max_left _ _) hn
  have hn_ge_log : 2 * M * Real.log (6 * M) ≤ n_r := by
    have h2 := le_trans (le_max_right _ _) hn
    have heq1 : 2 * M = 13040 / (ε ^ ((5 : ℝ) / 2) * Pfac) := by dsimp [M]; ring
    have heq2 : 6 * M = 39120 / (ε ^ ((5 : ℝ) / 2) * Pfac) := by dsimp [M]; ring
    rw [heq1, heq2]; exact h2
  -- m_lb ≥ 13040 / ε^(5/2) * log(39120 / ε^(5/2)) > 10^5 and > m0 ε
  have hmlb_ge1 : 13040 / ε ^ ((5 : ℝ) / 2) * Real.log (39120 / ε ^ ((5 : ℝ) / 2)) ≤ m_lb := by
    have hmul := mul_le_mul_of_nonneg_left hn_ge_log hPfac_pos.le
    have hlhs : Pfac * (2 * M * Real.log (6 * M)) =
        13040 / ε ^ ((5 : ℝ) / 2) * Real.log (39120 / (ε ^ ((5 : ℝ) / 2) * Pfac)) := by
      have h6M : 6 * M = 39120 / (ε ^ ((5 : ℝ) / 2) * Pfac) := by dsimp [M]; ring
      rw [h6M]; dsimp [M]; field_simp [hPfac_pos.ne', hε52_pos.ne']; ring
    have hlog_mono : Real.log (39120 / ε ^ ((5 : ℝ) / 2)) ≤
        Real.log (39120 / (ε ^ ((5 : ℝ) / 2) * Pfac)) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ hε52_pos (mul_pos hε52_pos hPfac_pos)]
      nlinarith
    have hfac : 0 ≤ 13040 / ε ^ ((5 : ℝ) / 2) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hlog_mono hfac
    dsimp [m_lb, Pfac] at *
    linarith
  have hmlb_gt_100k : 100000 < m_lb := by
    have hlog_ge : Real.log 39120 ≤ Real.log (39120 / ε ^ ((5 : ℝ) / 2)) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε52_pos]; linarith)
    have hdiv_ge : 13040 ≤ 13040 / ε ^ ((5 : ℝ) / 2) := by
      rw [le_div_iff₀ hε52_pos]; linarith
    have h10 := ten_lt_log_39120
    nlinarith
  have hn_ge2 : 2 ≤ n_r := by
    have : m_lb ≤ n_r := by
      dsimp [m_lb]; nlinarith [hPfac_le1]
    linarith
  have hmlb_sub1 : m_lb / 2 ≤ m_lb - 1 := by linarith
  -- (1) m0 ε ≤ m_lb
  have hm0_le : m0 ε ≤ m_lb := by
    unfold m0
    have hε52_le_ε : ε ^ ((5 : ℝ) / 2) ≤ ε := by
      have h1 : ε ^ ((5 : ℝ) / 2) ≤ ε ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
      simpa using h1
    have hlog_le : Real.log (175 / ε) ≤ Real.log (39120 / ε ^ ((5 : ℝ) / 2)) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ hε0 hε52_pos]; nlinarith
    have hlog_pos : 0 < Real.log (175 / ε) := by
      refine Real.log_pos ?_; rw [one_lt_div hε0]; linarith
    have hcoeff : 864 / ε ≤ 13040 / ε ^ ((5 : ℝ) / 2) := by
      rw [div_le_div_iff₀ hε0 hε52_pos]; nlinarith
    have hprod := mul_le_mul hcoeff hlog_le hlog_pos.le (by positivity)
    linarith
  -- (2) n_r^(1 - β) ≤ (1/340) ε^(3/2) (m_lb - 1)
  have hspec_ok : n_r ^ (1 - β) ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) * (m_lb - 1) := by
    have hn_pos : 0 < n_r := by linarith
    have hpow_β : 680 / (ε ^ ((3 : ℝ) / 2) * Pfac) ≤ n_r ^ β := by
      have h1 := Real.rpow_le_rpow (by positivity) hn_ge_pow hβ0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one] at h1
      exact h1
    have h680 : 680 ≤ ε ^ ((3 : ℝ) / 2) * Pfac * n_r ^ β := by
      have := (div_le_iff₀ (mul_pos hε32_pos hPfac_pos)).mp hpow_β
      linarith
    have hn1b : n_r ^ (1 - β) * n_r ^ β = n_r := by
      rw [← Real.rpow_add hn_pos]; simp
    have h2n : n_r ^ (1 - β) ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) * (m_lb / 2) := by
      have hmul : n_r ^ (1 - β) * (ε ^ ((3 : ℝ) / 2) * Pfac * n_r ^ β) =
          ε ^ ((3 : ℝ) / 2) * m_lb := by
        dsimp [m_lb, Pfac]
        calc n_r ^ (1 - β) * (ε ^ ((3 : ℝ) / 2) * p ^ C_sp ε * n_r ^ β)
            = ε ^ ((3 : ℝ) / 2) * p ^ C_sp ε * (n_r ^ (1 - β) * n_r ^ β) := by ring
          _ = ε ^ ((3 : ℝ) / 2) * (p ^ C_sp ε * n_r) := by rw [hn1b]; ring
      have h1 : 680 * n_r ^ (1 - β) ≤ ε ^ ((3 : ℝ) / 2) * m_lb := by
        have h := mul_le_mul_of_nonneg_left h680 (Real.rpow_pos_of_pos hn_pos (1 - β)).le
        linarith
      linarith
    have hfac : 0 ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) := by positivity
    nlinarith
  -- (3) (3260 / ε^(5/2)) ln(2 n_r + 1) ≤ m_lb - 1
  have hround_ok : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * n_r + 1) ≤ m_lb - 1 := by
    have hcl := claim_x_div_log_3x (by linarith : 1 ≤ M) hn_ge_log
    have hlog3n_pos : 0 < Real.log (3 * n_r) := Real.log_pos (by linarith)
    have hlt_n : M * Real.log (3 * n_r) < n_r := (lt_div_iff₀ hlog3n_pos).mp hcl
    have hlog_2n1 : Real.log (2 * n_r + 1) < Real.log (3 * n_r) :=
      Real.log_lt_log (by linarith) (by linarith)
    have h1 : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (3 * n_r) < m_lb / 2 := by
      have hmul := mul_lt_mul_of_pos_left hlt_n (by positivity : 0 < Pfac / 2)
      have hlhs : Pfac / 2 * (M * Real.log (3 * n_r)) =
          3260 / ε ^ ((5 : ℝ) / 2) * Real.log (3 * n_r) := by
        dsimp [M]; field_simp; ring
      have hrhs : Pfac / 2 * n_r = m_lb / 2 := by dsimp [m_lb]; ring
      linarith
    have hfac : 0 < 3260 / ε ^ ((5 : ℝ) / 2) := by positivity
    nlinarith
  exact ⟨hn_ge2, hm0_le, hspec_ok, hround_ok⟩

/-- Helper for Theorem 1(b): `m0 ε < 600000 / ε^(5/2)` for all `ε ∈ (0, 1]`. -/
lemma m0_lt_600k_div_eps52 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    m0 ε < 600000 / ε ^ ((5 : ℝ) / 2) := by
  unfold m0
  have hε32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
  have hε52_pos : 0 < ε ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
  have hlog175 : Real.log (175 / ε) < 6.2 / Real.sqrt ε := by
    have h1 : Real.log 175 < 5.2 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hpow : (2.7182818283 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      have h5eq : Real.exp 1 ^ 5 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      have h02 : (1.2 : ℝ) ≤ Real.exp 0.2 := by
        have := Real.add_one_le_exp (0.2 : ℝ); linarith
      have h5num : (148 : ℝ) < (2.7182818283 : ℝ) ^ 5 := by norm_num
      have hadd : Real.exp 5 * Real.exp 0.2 = Real.exp 5.2 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (0.2 : ℝ)]
    have h2 : Real.log (1 / ε) < 1 / Real.sqrt ε := by
      have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
      set t : ℝ := 1 / Real.sqrt ε
      have ht_pos : 0 < t := by positivity
      have hinv : 1 / ε = t ^ 2 := by
        dsimp [t]; rw [div_pow, one_pow, Real.sq_sqrt hε0.le]
      have h2log : Real.log (1 / ε) = 2 * Real.log t := by
        rw [hinv, Real.log_pow]; push_cast; ring
      have hlt2 : Real.log (t / 2) ≤ t / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div ht_pos.ne' (by norm_num)] at hlt2
      have hlog2 : Real.log 2 < 1 := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        have := Real.exp_one_gt_d9; linarith
      linarith
    have hsplit : Real.log (175 / ε) = Real.log 175 + Real.log (1 / ε) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
    rw [hsplit]
    have hsq_le1 : Real.sqrt ε ≤ 1 := by
      calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
        _ = 1 := Real.sqrt_one
    have h52_le : 5.2 ≤ 5.2 / Real.sqrt ε := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hε0)]; linarith
    have h62 : 5.2 / Real.sqrt ε + 1 / Real.sqrt ε = 6.2 / Real.sqrt ε := by ring
    linarith
  have h1 : 864 / ε * Real.log (175 / ε) < 864 / ε * (6.2 / Real.sqrt ε) :=
    mul_lt_mul_of_pos_left hlog175 (by positivity)
  have h2 : 864 / ε * (6.2 / Real.sqrt ε) = (864 * 6.2) / ε ^ ((3 : ℝ) / 2) := by
    have h32 : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
      rw [show ((3 : ℝ) / 2) = 1 + (1 / 2) by norm_num, Real.rpow_add hε0,
          Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h32]; ring
  have h3 : (864 * 6.2) / ε ^ ((3 : ℝ) / 2) < 600000 / ε ^ ((5 : ℝ) / 2) := by
    have h52_le_32 : ε ^ ((5 : ℝ) / 2) ≤ ε ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
    rw [div_lt_div_iff₀ hε32_pos hε52_pos]; nlinarith
  linarith

/-- Helper for Theorem 1(b): Branch 2 strictly beats `n^a'` via `(1/10) √ε n^(1/4) > n^a'`. -/
lemma branch2_beats_a_prime {ε β n_r a' : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ1 : β ≤ 1)
    (hn_gt1 : 1 < n_r) (ha'_lt : a' < 0.01)
    (hx_gt : 600000 / ε ^ ((5 : ℝ) / 2) < n_r ^ (β / 4)) :
    n_r ^ a' < (1 / 10 : ℝ) * Real.sqrt ε * n_r ^ ((1 : ℝ) / 4) := by
  have hn_pos : 0 < n_r := by linarith
  have hε52_pos : 0 < ε ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
  set x : ℝ := n_r ^ (β / 4)
  have hpow1 : x ^ ((24 : ℝ) / 25) ≤ n_r ^ ((1 : ℝ) / 4 - a') := by
    calc x ^ ((24 : ℝ) / 25) = n_r ^ ((β / 4) * ((24 : ℝ) / 25)) := by
          dsimp [x]; rw [← Real.rpow_mul hn_pos.le]
      _ ≤ n_r ^ ((1 : ℝ) / 4 - a') :=
          Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
  have h600k_24 : (300000 : ℝ) < (600000 : ℝ) ^ ((24 : ℝ) / 25) := by
    have h25 : (300000 : ℝ) ^ (25 : ℕ) < (600000 : ℝ) ^ (24 : ℕ) := by
      have hfac : (600000 : ℝ) ^ (24 : ℕ) = (2 : ℝ) ^ (24 : ℕ) * (300000 : ℝ) ^ (24 : ℕ) := by
        rw [← mul_pow]; norm_num
      rw [hfac, pow_succ]
      have h24 : (300000 : ℝ) < (2 : ℝ) ^ (24 : ℕ) := by norm_num
      have hpos : (0 : ℝ) < (300000 : ℝ) ^ (24 : ℕ) := by positivity
      nlinarith
    have hlt := Real.rpow_lt_rpow (by positivity) h25 (by norm_num : (0 : ℝ) < 1 / 25)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at hlt
    norm_num at hlt
    exact hlt
  have hpow_x : (300000 : ℝ) / ε ^ ((12 : ℝ) / 5) < x ^ ((24 : ℝ) / 25) := by
    have h1' : (600000 / ε ^ ((5 : ℝ) / 2)) ^ ((24 : ℝ) / 25) < x ^ ((24 : ℝ) / 25) :=
      Real.rpow_lt_rpow (by positivity) hx_gt (by norm_num)
    rw [Real.div_rpow (by norm_num) hε52_pos.le, ← Real.rpow_mul hε0.le] at h1'
    norm_num at h1'
    have h2' : (300000 : ℝ) / ε ^ ((12 : ℝ) / 5) <
        (600000 : ℝ) ^ ((24 : ℝ) / 25) / ε ^ ((12 : ℝ) / 5) :=
      div_lt_div_of_pos_right h600k_24 (Real.rpow_pos_of_pos hε0 _)
    linarith
  have hε_comp : 1 ≤ Real.sqrt ε / ε ^ ((12 : ℝ) / 5) := by
    rw [one_le_div (Real.rpow_pos_of_pos hε0 _), Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
  have hfinal : (30000 : ℝ) ≤ (1 / 10 : ℝ) * Real.sqrt ε * (300000 / ε ^ ((12 : ℝ) / 5)) := by
    have : (1 / 10 : ℝ) * Real.sqrt ε * (300000 / ε ^ ((12 : ℝ) / 5)) =
        30000 * (Real.sqrt ε / ε ^ ((12 : ℝ) / 5)) := by ring
    rw [this]; nlinarith
  have h1 : 1 < (1 / 10 : ℝ) * Real.sqrt ε * n_r ^ ((1 : ℝ) / 4 - a') := by
    have hstrict : (1 / 10 : ℝ) * Real.sqrt ε * (300000 / ε ^ ((12 : ℝ) / 5)) <
        (1 / 10 : ℝ) * Real.sqrt ε * n_r ^ ((1 : ℝ) / 4 - a') :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le hpow_x hpow1) (by positivity)
    linarith
  have hmul := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hn_pos a')
  have hrhs : (1 / 10 : ℝ) * Real.sqrt ε * n_r ^ ((1 : ℝ) / 4 - a') * n_r ^ a' =
      (1 / 10 : ℝ) * Real.sqrt ε * n_r ^ ((1 : ℝ) / 4) := by
    rw [mul_assoc, ← Real.rpow_add hn_pos]; ring_nf
  linarith

/-- Helper for Theorem 1(b): spectral threshold `n^(1-β) ≤ (1/340) ε^(3/2) (m_lb - 1)`. -/
lemma n1_spec_ok {ε β n_r x m_lb : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hx_pos : 0 < x) (hmul : n_r ^ (1 - β) * x = m_lb)
    (hx_gt : 600000 / ε ^ ((5 : ℝ) / 2) < x)
    (hmlb_sub1 : m_lb / 2 ≤ m_lb - 1) (hmlb_pos : 0 < m_lb) :
    n_r ^ (1 - β) ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) * (m_lb - 1) := by
  have hε52_pos : 0 < ε ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
  have hε32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
  have h2 : 2 / x < 1 / 340 * ε ^ ((3 : ℝ) / 2) := by
    rw [div_lt_iff₀ hx_pos]
    have h52_le_32 : ε ^ ((5 : ℝ) / 2) ≤ ε ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
    have h1 : 600000 < x * ε ^ ((5 : ℝ) / 2) := (div_lt_iff₀ hε52_pos).mp hx_gt
    nlinarith
  have h3 : n_r ^ (1 - β) < 1 / 340 * ε ^ ((3 : ℝ) / 2) * (m_lb / 2) := by
    have h := mul_lt_mul_of_pos_right h2 (by positivity : 0 < m_lb / 2)
    have hlhs : 2 / x * (m_lb / 2) = n_r ^ (1 - β) := by
      rw [← hmul]; field_simp [hx_pos.ne']
    linarith
  have hfac : 0 ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) := by positivity
  nlinarith

/-- Helper for Theorem 1(b): rounding floor `(3260 / ε^(5/2)) ln(2 n_r + 1) ≤ m_lb - 1`. -/
lemma n1_round_ok {ε β n_r x m_lb M₁ : ℝ} (hε0 : 0 < ε) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hM1_def : M₁ = 26080 / (β * ε ^ ((5 : ℝ) / 2))) (hM1_ge : 1 ≤ M₁)
    (hx_ge : 2 * M₁ * Real.log (6 * M₁) ≤ x) (hx_gt1 : 1 < x)
    (hn_ge2 : 2 ≤ n_r) (hn_eq : n_r = x ^ (4 / β))
    (hmlb_ge_x : x ≤ m_lb) (hmlb_sub1 : m_lb / 2 ≤ m_lb - 1) :
    3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * n_r + 1) ≤ m_lb - 1 := by
  have hε52_pos : 0 < ε ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
  have hx_pos : 0 < x := by linarith
  have hn_pos : 0 < n_r := by linarith
  have hcl := claim_x_div_log_3x hM1_ge hx_ge
  have hlog3x_pos : 0 < Real.log (3 * x) := Real.log_pos (by linarith)
  have hlt_x : M₁ * Real.log (3 * x) < x := (lt_div_iff₀ hlog3x_pos).mp hcl
  have hlog_2n1 : Real.log (2 * n_r + 1) < (4 / β) * Real.log (3 * x) := by
    have h1 : Real.log (2 * n_r + 1) < Real.log (3 * n_r) :=
      Real.log_lt_log (by linarith) (by linarith)
    have h2 : Real.log (3 * n_r) = Real.log 3 + (4 / β) * Real.log x := by
      rw [Real.log_mul (by norm_num) hn_pos.ne', hn_eq, Real.log_rpow hx_pos]
    have h3 : (4 / β) * Real.log (3 * x) = (4 / β) * Real.log 3 + (4 / β) * Real.log x := by
      rw [Real.log_mul (by norm_num) hx_pos.ne']; ring
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h4b_gt1 : (1 : ℝ) < 4 / β := by rw [one_lt_div hβ0]; linarith
    linarith [mul_lt_mul_of_pos_right h4b_gt1 hlog3_pos]
  have h1 : 3260 / ε ^ ((5 : ℝ) / 2) * ((4 / β) * Real.log (3 * x)) < x / 2 := by
    have hlhs : 3260 / ε ^ ((5 : ℝ) / 2) * ((4 / β) * Real.log (3 * x)) =
        (M₁ * Real.log (3 * x)) / 2 := by
      rw [hM1_def]; field_simp [hβ0.ne', hε52_pos.ne']; ring
    linarith
  have hfac : 0 < 3260 / ε ^ ((5 : ℝ) / 2) := by positivity
  have h2 : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * n_r + 1) <
      3260 / ε ^ ((5 : ℝ) / 2) * ((4 / β) * Real.log (3 * x)) :=
    mul_lt_mul_of_pos_left hlog_2n1 hfac
  linarith

/-- **Theorem 1(b) `n_1(ε, β)` Analytic Inequalities (`PROOFS_SPECTRAL_AKS.md` L396–419).**
Collects all deterministic inequalities needed for both Case 1 (Turán sparse branch) and
Case 2 (Dense Theorem 1(a) branch + Branch 2 beating `n^{a'}`). -/
theorem n1_implies_thm1b_bounds {ε β n_r : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hn : n1 ε β ≤ n_r) :
    let a : ℝ := 3 * β / (4 * C_sp ε)
    let a' : ℝ := a_prime ε β
    let p_0 : ℝ := n_r ^ (-a)
    let m_lb : ℝ := p_0 ^ C_sp ε * n_r
    (2 ≤ n_r) ∧
    -- Case 1: n^(a - a') ≥ 1 + n^(-(1 - a)) so n / (n^(1 - a) + 1) ≥ n^a'
    (1 + n_r ^ (-(1 - a)) ≤ n_r ^ (a - a')) ∧
    -- Case 2: exact m_lb = n^(1 - 3β/4) and all 3 hypotheses of Theorem 1(a)
    (m_lb = n_r ^ (1 - 3 / 4 * β)) ∧
    (0 < p_0 ∧ p_0 ≤ 1) ∧
    (m0 ε ≤ m_lb) ∧
    (n_r ^ (1 - β) ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) * (m_lb - 1)) ∧
    (3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * n_r + 1) ≤ m_lb - 1) ∧
    -- Branch 2 strictly beats n^a' via (1/10)√ε n^(1/4) > n^a'
    (n_r ^ a' < (1 / 10 : ℝ) * Real.sqrt ε * n_r ^ ((1 : ℝ) / 4)) ∧
    ((1 / 10 : ℝ) * Real.sqrt ε * n_r ^ ((1 : ℝ) / 4) ≤
      (1 / 10 : ℝ) * Real.sqrt ε * n_r ^ (1 - 3 / 4 * β)) := by
  intro a a' p_0 m_lb
  have hC := C_sp_bounds hε0 hε1
  have hC_gt100 : 100 < C_sp ε := lt_trans hC.1 hC.2.1
  have hC_pos : 0 < C_sp ε := by linarith
  have hε52_pos : 0 < ε ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
  have hε52_le1 : ε ^ ((5 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hε0.le hε1 (by norm_num)
  have hε32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε0 _
  set M₁ : ℝ := 26080 / (β * ε ^ ((5 : ℝ) / 2))
  have hM1_ge : 26080 ≤ M₁ := by
    dsimp [M₁]; rw [le_div_iff₀ (mul_pos hβ0 hε52_pos)]
    have : β * ε ^ ((5 : ℝ) / 2) ≤ 1 := mul_le_one₀ hβ1 hε52_pos.le hε52_le1
    nlinarith
  have h2M1_pos : 0 < 2 * M₁ * Real.log (6 * M₁) := by
    have : 1 < 6 * M₁ := by linarith
    exact mul_pos (by positivity) (Real.log_pos this)
  have hn_pos : 0 < n_r := by
    unfold n1 at hn
    have hbase : 0 < 52160 / (β * ε ^ ((5 : ℝ) / 2)) *
        Real.log (156480 / (β * ε ^ ((5 : ℝ) / 2))) := by
      have heq1 : 52160 / (β * ε ^ ((5 : ℝ) / 2)) = 2 * M₁ := by dsimp [M₁]; ring
      have heq2 : 156480 / (β * ε ^ ((5 : ℝ) / 2)) = 6 * M₁ := by dsimp [M₁]; ring
      rw [heq1, heq2]; exact h2M1_pos
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hbase _) hn
  set x : ℝ := n_r ^ (β / 4)
  have hx_ge : 2 * M₁ * Real.log (6 * M₁) ≤ x := by
    unfold n1 at hn
    have heq1 : 52160 / (β * ε ^ ((5 : ℝ) / 2)) = 2 * M₁ := by dsimp [M₁]; ring
    have heq2 : 156480 / (β * ε ^ ((5 : ℝ) / 2)) = 6 * M₁ := by dsimp [M₁]; ring
    rw [heq1, heq2] at hn
    have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos h2M1_pos _).le hn (by positivity : 0 ≤ β / 4)
    rw [← Real.rpow_mul h2M1_pos.le] at h1
    have hcancel : (4 / β) * (β / 4) = 1 := by field_simp
    rw [hcancel, Real.rpow_one] at h1
    exact h1
  have hx_gt_600k_fac : 600000 / (β * ε ^ ((5 : ℝ) / 2)) < x := by
    have hlog_ge : (35 / 3 : ℝ) < Real.log (6 * M₁) := by
      have h1 := log_156480_gt
      have h2 : Real.log 156480 ≤ Real.log (6 * M₁) :=
        Real.log_le_log (by norm_num) (by linarith)
      linarith
    have h1 : 52160 / (β * ε ^ ((5 : ℝ) / 2)) * (35 / 3) < 2 * M₁ * Real.log (6 * M₁) := by
      have heq : 2 * M₁ = 52160 / (β * ε ^ ((5 : ℝ) / 2)) := by dsimp [M₁]; ring
      rw [heq]; exact mul_lt_mul_of_pos_left hlog_ge (by positivity)
    have h2 : 600000 / (β * ε ^ ((5 : ℝ) / 2)) < 52160 / (β * ε ^ ((5 : ℝ) / 2)) * (35 / 3) := by
      have hpos : 0 < 1 / (β * ε ^ ((5 : ℝ) / 2)) := by positivity
      have hnum : (600000 : ℝ) < 52160 * (35 / 3) := by norm_num
      have : 600000 / (β * ε ^ ((5 : ℝ) / 2)) = 600000 * (1 / (β * ε ^ ((5 : ℝ) / 2))) := by ring
      have : 52160 / (β * ε ^ ((5 : ℝ) / 2)) * (35 / 3) =
          (52160 * (35 / 3)) * (1 / (β * ε ^ ((5 : ℝ) / 2))) := by ring
      nlinarith
    linarith
  have hx_gt_600k_eps : 600000 / ε ^ ((5 : ℝ) / 2) < x := by
    have h1 : 600000 / ε ^ ((5 : ℝ) / 2) ≤ 600000 / (β * ε ^ ((5 : ℝ) / 2)) := by
      rw [div_le_div_iff₀ hε52_pos (mul_pos hβ0 hε52_pos)]; nlinarith
    linarith
  have hx_gt_600k : 600000 < x := by
    have h1 : 600000 ≤ 600000 / ε ^ ((5 : ℝ) / 2) := by
      rw [le_div_iff₀ hε52_pos]; linarith
    linarith
  have hx_pos : 0 < x := by linarith
  have hn_eq_xpow : n_r = x ^ (4 / β) := by
    dsimp [x]; rw [← Real.rpow_mul hn_pos.le]
    have : β / 4 * (4 / β) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hn_gt1 : 1 < n_r := by
    rw [hn_eq_xpow]
    exact Real.one_lt_rpow (by linarith) (by positivity)
  have hn_ge2 : 2 ≤ n_r := by
    have h1 : x ≤ n_r := by
      rw [hn_eq_xpow]
      have h4b : (1 : ℝ) ≤ 4 / β := by rw [le_div_iff₀ hβ0]; linarith
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ (4 / β) := Real.rpow_le_rpow_of_exponent_le (by linarith) h4b
    linarith
  -- Bounds on a, a'
  have ha_lt : a < 0.01 := by
    dsimp [a]; rw [div_lt_iff₀ (by linarith)]; linarith
  have ha'_lt : a' < 0.01 := by
    dsimp [a', a_prime]; rw [div_lt_iff₀ (by linarith)]; linarith
  have ha_pos : 0 < a := by dsimp [a]; positivity
  -- (1) Case 1 inequality: 1 + n_r^(-(1 - a)) ≤ n_r^(a - a')
  have hcase1 : 1 + n_r ^ (-(1 - a)) ≤ n_r ^ (a - a') := by
    have h1a_gt_half : (1 / 2 : ℝ) < 1 - a := by linarith
    have hn1a_gt_x : x < n_r ^ (1 - a) := by
      have h1 : n_r ^ (β / 4) ≤ n_r ^ (1 - a) :=
        Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
      -- In fact x < x^2 ≤ n^(1/2) < n^(1 - a)
      have h2 : n_r ^ (β / 4) < n_r ^ (1 - a) :=
        Real.rpow_lt_rpow_of_exponent_lt hn_gt1 (by linarith)
      exact h2
    have hlogn_gt : 53 / β < Real.log n_r := by
      have hlogx : 53 / 4 < Real.log x := lt_trans log_600000_gt (Real.log_lt_log (by norm_num) hx_gt_600k)
      have hlogn_eq : Real.log n_r = (4 / β) * Real.log x := by
        rw [hn_eq_xpow, Real.log_rpow hx_pos]
      rw [hlogn_eq]
      have h1 : (4 / β) * (53 / 4) < (4 / β) * Real.log x :=
        mul_lt_mul_of_pos_left hlogx (by positivity)
      have h2 : (4 / β) * (53 / 4) = 53 / β := by field_simp
      linarith
    have ha_diff : a - a' = β / (12 * C_sp ε) := by
      dsimp [a, a', a_prime]; field_simp; ring
    have hlog17_pos : 0 < Real.log (17 / Real.sqrt ε) := by
      refine Real.log_pos ?_; rw [one_lt_div (Real.sqrt_pos.mpr hε0)]
      have : Real.sqrt ε ≤ 1 := by
        calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε1
          _ = 1 := Real.sqrt_one
      linarith
    have hlog17_lt : Real.log (17 / Real.sqrt ε) < 17 / Real.sqrt ε := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 17 / Real.sqrt ε)
      linarith
    have ha_diff_lb : β * ε / (528 * Real.log (17 / Real.sqrt ε)) < a - a' := by
      rw [ha_diff, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hC_lt : C_sp ε < 44 * Real.log (17 / Real.sqrt ε) / ε :=
        lt_of_le_of_lt hC.2.2.1 hC.2.2.2
      have hmul := mul_lt_mul_of_pos_left hC_lt (by positivity : 0 < 12 * β * ε)
      have hrhs : 12 * β * ε * (44 * Real.log (17 / Real.sqrt ε) / ε) =
          β * (528 * Real.log (17 / Real.sqrt ε)) := by field_simp; ring
      linarith
    have ha_diff_logn : ε ^ ((3 : ℝ) / 2) / 170 < (a - a') * Real.log n_r := by
      have h1 : 53 * ε / (528 * Real.log (17 / Real.sqrt ε)) < (a - a') * Real.log n_r := by
        have hmul := mul_lt_mul'' ha_diff_lb hlogn_gt (by positivity) (by positivity)
        have hlhs : β * ε / (528 * Real.log (17 / Real.sqrt ε)) * (53 / β) =
            53 * ε / (528 * Real.log (17 / Real.sqrt ε)) := by field_simp
        linarith
      have h2 : ε ^ ((3 : ℝ) / 2) / 170 < 53 * ε / (528 * Real.log (17 / Real.sqrt ε)) := by
        have hε32_eq : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
          rw [show ((3 : ℝ) / 2) = 1 + (1 / 2) by norm_num, Real.rpow_add hε0,
              Real.rpow_one, Real.sqrt_eq_rpow]
        rw [hε32_eq, div_lt_div_iff₀ (by norm_num) (by positivity)]
        have h3 : 528 * Real.log (17 / Real.sqrt ε) < 528 * (17 / Real.sqrt ε) := by linarith
        have h4 : ε * Real.sqrt ε * (528 * Real.log (17 / Real.sqrt ε)) <
            ε * Real.sqrt ε * (528 * (17 / Real.sqrt ε)) :=
          mul_lt_mul_of_pos_left h3 (mul_pos hε0 (Real.sqrt_pos.mpr hε0))
        have h5 : ε * Real.sqrt ε * (528 * (17 / Real.sqrt ε)) = 8976 * ε := by
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hε0)]; norm_num
        linarith
      linarith
    have hprod_gt1 : 1 < n_r ^ (1 - a) * ((a - a') * Real.log n_r) := by
      have h1 : 600000 / ε ^ ((5 : ℝ) / 2) < n_r ^ (1 - a) := lt_trans hx_gt_600k_eps hn1a_gt_x
      have hmul := mul_lt_mul'' h1 ha_diff_logn (by positivity) (by positivity)
      have hratio : (600000 / ε ^ ((5 : ℝ) / 2)) * (ε ^ ((3 : ℝ) / 2) / 170) =
          600000 / (170 * ε) := by
        have hpow : ε ^ ((5 : ℝ) / 2) = ε ^ ((3 : ℝ) / 2) * ε := by
          rw [show ((5 : ℝ) / 2) = (3 / 2) + 1 by norm_num, Real.rpow_add hε0, Real.rpow_one]
        rw [hpow]; field_simp
      rw [hratio] at hmul
      have hbig : (1 : ℝ) < 600000 / (170 * ε) := by
        rw [one_lt_div (by positivity)]; linarith
      linarith
    have hneg_lt : n_r ^ (-(1 - a)) < (a - a') * Real.log n_r := by
      rw [Real.rpow_neg hn_pos.le, inv_eq_one_div, div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      linarith
    have hexp_ge : 1 + (a - a') * Real.log n_r ≤ n_r ^ (a - a') := by
      rw [Real.rpow_def_of_pos hn_pos]
      have h := Real.add_one_le_exp (Real.log n_r * (a - a'))
      have hcomm : Real.log n_r * (a - a') = (a - a') * Real.log n_r := mul_comm _ _
      linarith
    linarith
  -- (2) Exact m_lb = n^(1 - 3β/4)
  have hmlb_eq : m_lb = n_r ^ (1 - 3 / 4 * β) := by
    dsimp [m_lb, p_0]
    rw [← Real.rpow_mul hn_pos.le]
    have hcancel : -a * C_sp ε = -(3 / 4 * β) := by dsimp [a]; field_simp
    rw [hcancel]
    conv_rhs => rw [show (1 - 3 / 4 * β : ℝ) = -(3 / 4 * β) + 1 by ring]
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  have hp0_bounds : 0 < p_0 ∧ p_0 ≤ 1 := by
    refine ⟨Real.rpow_pos_of_pos hn_pos _, ?_⟩
    dsimp [p_0]
    calc n_r ^ (-a) ≤ n_r ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
      _ = 1 := Real.rpow_zero _
  -- m_lb ≥ x AND m_lb / n^(1 - β) = x
  have hmlb_ge_x : x ≤ m_lb := by
    rw [hmlb_eq]; dsimp [x]
    exact Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)
  have hmlb_gt_600k : 600000 < m_lb := lt_of_lt_of_le hx_gt_600k hmlb_ge_x
  have hmlb_sub1 : m_lb / 2 ≤ m_lb - 1 := by linarith
  -- (3) m0 ε ≤ m_lb
  have hm0_le : m0 ε ≤ m_lb :=
    le_trans (m0_lt_600k_div_eps52 hε0 hε1).le (le_trans hx_gt_600k_eps.le hmlb_ge_x)
  -- (4) Spectral threshold: n^(1 - β) ≤ (1/340) ε^(3/2) (m_lb - 1)
  have hspec_ok : n_r ^ (1 - β) ≤ 1 / 340 * ε ^ ((3 : ℝ) / 2) * (m_lb - 1) := by
    have hmul : n_r ^ (1 - β) * x = m_lb := by
      rw [hmlb_eq]; dsimp [x]; rw [← Real.rpow_add hn_pos]; congr 1; ring
    exact n1_spec_ok hε0 hε1 hx_pos hmul hx_gt_600k_eps hmlb_sub1 (by linarith)
  -- (5) Chernoff rounding floor: (3260 / ε^(5/2)) ln(2 n_r + 1) ≤ m_lb - 1
  have hround_ok : 3260 / ε ^ ((5 : ℝ) / 2) * Real.log (2 * n_r + 1) ≤ m_lb - 1 :=
    n1_round_ok hε0 hβ0 hβ1 rfl (by linarith) hx_ge (by linarith) hn_ge2 hn_eq_xpow
      hmlb_ge_x hmlb_sub1
  -- (6) Branch 2 beats n^a': n^a' < (1/10)√ε n^(1/4) ≤ (1/10)√ε n^(1 - 3β/4)
  have hbranch2_beat : n_r ^ a' < (1 / 10 : ℝ) * Real.sqrt ε * n_r ^ ((1 : ℝ) / 4) :=
    branch2_beats_a_prime hε0 hε1 hβ1 hn_gt1 ha'_lt hx_gt_600k_eps
  have hbranch2_mono : (1 / 10 : ℝ) * Real.sqrt ε * n_r ^ ((1 : ℝ) / 4) ≤
      (1 / 10 : ℝ) * Real.sqrt ε * n_r ^ (1 - 3 / 4 * β) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn_gt1.le (by linarith)) (by positivity)
  exact ⟨hn_ge2, hcase1, hmlb_eq, hp0_bounds, hm0_le, hspec_ok, hround_ok,
         hbranch2_beat, hbranch2_mono⟩

end LockedAnalyticBounds

end SpectralAKS
