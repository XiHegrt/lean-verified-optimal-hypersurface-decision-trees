import Odt.Proof.Geometry.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field

namespace Odt
open Filter Topology

variable {n d : ℕ} {Y : Type} {xs : Dataset n d Y} {H : Planes n d} {δ : ℝ}

def Admissible (xs : Dataset n d Y) (δ : ℝ) (f g : AffineRule d) : Prop :=
  (∑ j, (g.a j - f.a j)^2) + (g.b - f.b)^2 < δ^2 ∧
  ∀ i, (0 < valAt xs f.coeff i → 0 < valAt xs g.coeff i) ∧
    (valAt xs f.coeff i < 0 → valAt xs g.coeff i < 0) ∧ valAt xs g.coeff i ≠ 0

theorem perturb (gp : GeneralPosition xs) (hd : Defines xs H) (hδ : 0 < δ)
    (r : DataRule n d) (P : Finset (Fin n)) :
    ∃ g, Admissible xs δ (H r) g ∧ ∀ i ∈ r.val, (0 < valAt xs g.coeff i ↔ i ∈ P) := by
  obtain ⟨b, hb⟩ := gp.interpolate r.val (by rw [r.property]; omega)
    (fun i ↦ if i ∈ P then 1 else -1)
  let f := (H r).coeff
  let c (t : ℝ) := f + t • b
  have nz : ∃ j, f.1 j ≠ 0 := by
    by_contra! h
    exact (H r).nonzero (funext h)
  obtain ⟨j, hj⟩ := nz
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), (c t).1 j ≠ 0 := by
    apply ContinuousAt.eventually_ne
    · simp only [c, Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      fun_prop
    · simpa [c] using hj
  let distSq (t : ℝ) := (∑ l, ((c t).1 l - f.1 l)^2) + ((c t).2 - f.2)^2
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), distSq t < δ^2 := by
    apply ContinuousAt.eventually_lt _ continuousAt_const
    · simp [distSq, c, sq_pos_of_pos hδ]
    · simp only [distSq, c, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst,
        Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      fun_prop
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, (0 < valAt xs f i → 0 < valAt xs (c t) i) ∧
      (valAt xs f i < 0 → valAt xs (c t) i < 0) := by
    apply eventually_all.mpr
    intro i
    have cont : ContinuousAt (fun t ↦ valAt xs (c t) i) 0 := by
      simp only [c, valAt_add, valAt_smul]; fun_prop
    apply Eventually.and
    · by_cases h : 0 < valAt xs f i
      · exact (continuousAt_const.eventually_lt cont (by simpa [c] using h)).mono
          fun _ ht _ ↦ ht
      · simp [h]
    · by_cases h : valAt xs f i < 0
      · exact (cont.eventually_lt continuousAt_const (by simpa [c] using h)).mono
          fun _ ht _ ↦ ht
      · simp [h]
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hn, hc, hs⟩ := (ht.and ((hn.and (hc.and hs)).filter_mono
    nhdsWithin_le_nhds)).exists
  let g : AffineRule d := ⟨(c t).1, (c t).2, fun he ↦ hn (congrFun he j)⟩
  have boundary (i) (hi : i ∈ r.val) :
      valAt xs g.coeff i = t * (if i ∈ P then 1 else -1) := by
    change valAt xs (f + t • b) i = _
    rw [valAt_add, valAt_smul, hb i hi, hd r i hi, zero_add]
  refine ⟨g, ⟨hc, fun i ↦ ⟨(hs i).1, (hs i).2, ?_⟩⟩, fun i hi ↦ ?_⟩
  · rcases lt_trichotomy (valAt xs f i) 0 with h | h | h
    · exact ((hs i).2 h).ne
    · rw [boundary i ((hd.exact gp r i).mp h)]
      split <;> simp [ht.ne']
    · exact ((hs i).1 h).ne'
  · rw [boundary i hi]
    split <;> simp_all only [mul_one, mul_neg, neg_pos, not_lt_of_ge ht.le]

end Odt
