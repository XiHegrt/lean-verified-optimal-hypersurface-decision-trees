import Odt.Spec.«predictive-losses».Routing
import Odt.Spec.«predictive-losses».Realization

namespace Odt
open Finset

variable {n d : ℕ} {Y : Type} {xs : Dataset n d Y} {H : Planes n d} {δ : ℝ}
  {t : DataTree n d Unit}

theorem Routes.predict_eq {T : AffineTree d Y} {c : Leaf t → Y} {L : Fin n → Leaf t → Prop}
    (hr : Routes xs t T c L) {i : Fin n} {a : Leaf t} (ha : L i a) :
    predict (xs i).1 T = c a := by
  induction t generalizing T with
  | leaf =>
    cases T with
    | leaf => cases a; exact hr
    | node => contradiction
  | node u r v hu hv =>
    cases T with
    | leaf => contradiction
    | node A g B =>
      obtain ⟨hp, hn, hA, hB⟩ := hr
      rw [predict]
      rcases a with a | b
      · rw [if_pos (hp i a ha)]
        exact hu hA ha
      · rw [if_neg (hn i b ha)]
        exact hv hB ha

/- Restrict the graph of the selected leaves to each subtree, keeping its labels even
when no samples reach that subtree. -/
private theorem realize_routes (gp : GeneralPosition xs) (hd : Defines xs H) (hδ : 0 < δ)
    (c : Leaf t → Y) (L : Fin n → Leaf t → Prop)
    (unique : ∀ i a b, L i a → L i b → a = b)
    (ok : ∀ i a, L i a → Reachable xs H t i a) :
    ∃ T, Realizes xs H δ t T ∧ Routes xs t T c L := by
  classical
  induction t with
  | leaf => exact ⟨.leaf (c ()), trivial, rfl⟩
  | node u r v hu hv =>
    obtain ⟨A, ha, ra⟩ := hu (fun a ↦ c (Sum.inl a)) (fun i a ↦ L i (Sum.inl a))
      (fun i a b x y ↦ Sum.inl.inj (unique i _ _ x y))
      (fun i a h ↦ (ok i (Sum.inl a) h).2)
    obtain ⟨B, hb, rb⟩ := hv (fun b ↦ c (Sum.inr b)) (fun i b ↦ L i (Sum.inr b))
      (fun i a b x y ↦ Sum.inr.inj (unique i _ _ x y))
      (fun i b h ↦ (ok i (Sum.inr b) h).2)
    let P := univ.filter fun i ↦ ∃ a : Leaf u, L i (Sum.inl a)
    obtain ⟨g, hg, eg⟩ := perturb gp hd hδ r P
    refine ⟨.node A g B, ⟨hg, ha, hb⟩, ⟨?_, ?_, ra, rb⟩⟩
    · intro i a h
      rcases (ok i (Sum.inl a) h).1.eq_or_lt with e | e
      · exact ((eg i ((hd.exact gp r i).mp e.symm)).mpr
          (mem_filter.mpr ⟨mem_univ _, a, h⟩)).le
      · exact ((hg.2 i).1 e).le
    · intro i b h hpos
      have pos : 0 < valAt xs g.coeff i := lt_of_le_of_ne hpos (hg.2 i).2.2.symm
      rcases (ok i (Sum.inr b) h).1.eq_or_lt with e | e
      · obtain ⟨a, hl⟩ := (mem_filter.mp ((eg i ((hd.exact gp r i).mp e)).mp pos)).2
        cases unique i _ _ hl h
      · exact ((hg.2 i).2.1 e).not_ge hpos

/-- A single admissible perturbation realizes every prescribed leaf choice simultaneously,
including when different leaves have identical labels. -/
theorem simultaneous_realization (gp : GeneralPosition xs) (hd : Defines xs H) (hδ : 0 < δ)
    (c : Leaf t → Y) (l : Fin n → Leaf t) (hl : ∀ i, Reachable xs H t i (l i)) :
    ∃ T, Realizes xs H δ t T ∧ Routes xs t T c (fun i a ↦ l i = a) ∧
      predictions xs T = fun i ↦ c (l i) := by
  obtain ⟨T, hr, hs⟩ := realize_routes gp hd hδ c (fun i a ↦ l i = a)
    (fun _ _ _ ha hb ↦ ha.symm.trans hb) (fun i _ h ↦ h ▸ hl i)
  exact ⟨T, hr, hs, funext fun i ↦ hs.predict_eq (i := i) (a := l i) rfl⟩

end Odt
