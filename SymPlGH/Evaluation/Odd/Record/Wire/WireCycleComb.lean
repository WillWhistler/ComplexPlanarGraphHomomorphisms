module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCycleFactor

/-!
# The three-cycle state through the canonical routing of its moved letters

See Section 15.

* `routeUnits B sel`: the routing of `B` from a selection of its positions, with the units at the other positions; it
  depends only on the word and the selection.
* `cycleState_factor_struct`: the state of a three-cycle of `A ++ B` is `(1_A ⊗ ψ) y` as neutral maps, with
  `ψ = routeUnits B (cycSel A B g)` structural and `y` the state of the three-cycle `g'` of `A W` carried along the
  routing: `g' (cycF p) = cycF (g p)` at every moved position `p`. Any neutral lift of `ψ` then factors the state
  (`comp_idTensor_uncut`), and the lift can be chosen as a function of `ψ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv Equiv.Perm
open RecordDatum
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron)

namespace VerificationData
open VerShared (restWord routeValid_selRoute selRoute selWord)
open VerShared (RouteValid opCoords permOp)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws}

/-- **The routing of a word from a selection of its positions, with units at the other positions**: the routing
of `B` from `selWord ++ restWord` composed with the units of the rest (Lemma 15.24: the remaining inputs pass
the earlier letters by their supplied passages). It depends only on the word and the selection. -/
def routeUnits (B : List (Fin V.pieces)) (sel : Fin B.length → Bool) : Option (V.NMor (selWord B sel) B) :=
  (routeMor V (selWord B sel ++ restWord B sel) B
      (List.ofFn fun b : Fin B.length => selRoute B sel b)).map fun φ =>
    φ.comp (NMor.castSrc V (List.append_nil (selWord B sel)).symm
      ((NMor.id V (selWord B sel)).tensor (NMor.unitWord V (restWord B sel))))

/-- **The state of a three-cycle factors through the canonical routing of its moved letters** (Section 15): on a
word `A ++ B` of live pieces, `S = (1_A ⊗ ψ) y` as neutral maps, `ψ = routeUnits B (cycSel A B g)` structural, `y` the
state of the three-cycle `g'` of `A W` with `g' (cycF p) = cycF (g p)` at the moved positions `p`. -/
theorem cycleState_factor_struct (A B : List (Fin V.pieces)) (hl : V.LiveWord (A ++ B))
    (g : Perm (Fin (A ++ B).length)) (hg : g.IsThreeCycle)
    (hlet : ∀ i, g i ≠ i → (A ++ B).get (g i) = (A ++ B).get i) (S : V.NMor [] (A ++ B))
    (hS : S.ω = opCoords (A ++ B) (V.permOp (A ++ B) g)) :
    ∃ (y : V.NMor [] (A ++ cycW A B g)) (ψ : V.NMor (cycW A B g) B),
      routeUnits B (cycSel A B g) = some ψ ∧ V.IsStructural ψ ∧ (cycW A B g).length ≤ 3 ∧
      S = ((NMor.id V A).tensor ψ).comp y ∧
      ∃ g' : Perm (Fin (A ++ cycW A B g).length), g'.IsThreeCycle ∧
        (∀ i, g' i ≠ i → (A ++ cycW A B g).get (g' i) = (A ++ cycW A B g).get i) ∧
        y.ω = opCoords (A ++ cycW A B g) (V.permOp (A ++ cycW A B g) g') ∧
        ∀ (p : Fin (A ++ B).length) (q q' : Fin (A ++ cycW A B g).length), g p ≠ p →
          q.val = cycF A B g p → q'.val = cycF A B g (g p) → g' q = q' := by
  classical
  obtain ⟨x, hx12, hx23, hx13, hx3, hsupp⟩ := threeCycle_points g hg
  have hlenW : (A ++ cycW A B g).length = A.length + cycK A B g := by simp
  have hm1 : g x ≠ x := fun e => hx12 e.symm
  have hm2 : g (g x) ≠ g x := fun e => hx23 e.symm
  have hm3 : g (g (g x)) ≠ g (g x) := by rw [hx3]; exact hx13
  let X : Fin (A ++ cycW A B g).length := ⟨cycF A B g x, hlenW ▸ cycF_lt_of_moved A B g x x.isLt hm1⟩
  let Y : Fin (A ++ cycW A B g).length := ⟨cycF A B g (g x), hlenW ▸ cycF_lt_of_moved A B g _ (g x).isLt hm2⟩
  let Z : Fin (A ++ cycW A B g).length := ⟨cycF A B g (g (g x)), hlenW ▸ cycF_lt_of_moved A B g _ (g (g x)).isLt hm3⟩
  have hinj : ∀ a b : Fin (A ++ B).length, cycF A B g a = cycF A B g b → a = b :=
    fun a b h => Fin.ext (cycF_inj A B g a b a.isLt b.isLt h)
  have hXY : X ≠ Y := fun e => hx12 (hinj _ _ (congrArg Fin.val e))
  have hXZ : X ≠ Z := fun e => hx13 (hinj _ _ (congrArg Fin.val e))
  have hYZ : Y ≠ Z := fun e => hx23 (hinj _ _ (congrArg Fin.val e))
  -- the letters
  have hL : ∀ (u : Fin (A ++ B).length) (Uv : Fin (A ++ cycW A B g).length), Uv.val = cycF A B g u → g u ≠ u →
      (A ++ cycW A B g).get Uv = (A ++ B).get u := by
    intro u Uv hU hu
    have h := cycF_letter A B g u u.isLt hu
    rw [← hU, List.getElem?_eq_getElem Uv.isLt, List.getElem?_eq_getElem u.isLt] at h
    exact Option.some.inj h
  have hl2 : (A ++ B).get (g x) = (A ++ B).get x := hlet x hm1
  have hl3 : (A ++ B).get (g (g x)) = (A ++ B).get x := (hlet _ hm2).trans hl2
  have hLX : (A ++ cycW A B g).get X = (A ++ B).get x := hL x X rfl hm1
  have hLY : (A ++ cycW A B g).get Y = (A ++ B).get x := (hL _ Y rfl hm2).trans hl2
  have hLZ : (A ++ cycW A B g).get Z = (A ++ B).get x := (hL _ Z rfl hm3).trans hl3
  have hlet' : ∀ i, (swap X Z * swap X Y) i ≠ i → (A ++ cycW A B g).get ((swap X Z * swap X Y) i) = (A ++ cycW A B g).get i := by
    intro i hi
    by_cases h1 : i = X
    · subst h1
      rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hXY.symm hYZ, hLY, hLX]
    by_cases h2 : i = Y
    · subst h2
      rw [Perm.mul_apply, swap_apply_right, swap_apply_left, hLZ, hLY]
    by_cases h3 : i = Z
    · subst h3
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hXZ.symm hYZ.symm, swap_apply_right, hLX, hLZ]
    · exact absurd (by rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne h1 h3]) hi
  have hg' : (swap X Z * swap X Y).IsThreeCycle := isThreeCycle_swap_mul_swap_same hXZ hXY hYZ.symm
  have hlW : V.LiveWord (A ++ cycW A B g) := VerComp.LiveWord.append (VerComp.LiveWord.left hl)
    (VerComp.LiveWord.left ((routeValid_selRoute B (cycSel A B g)).liveWord_src (VerComp.LiveWord.right hl)))
  obtain ⟨y, -, hy⟩ := placedCycle (A ++ cycW A B g) hlW _ hg' hlet'
  -- the routing of `B`
  let ord : List ℕ := List.ofFn fun b : Fin B.length => selRoute B (cycSel A B g) b
  have hord : ∀ p < B.length, ord.getD p 0 = selRoute B (cycSel A B g) p := fun p hp => by
    simp [ord, List.getD_eq_getElem?_getD, hp]
  have hnd : ord.Nodup := List.nodup_ofFn.mpr fun a b h =>
    Fin.ext ((routeValid_selRoute B (cycSel A B g)).inj a a.isLt b b.isLt h)
  have hlen : ord.length = B.length := List.length_ofFn
  have hv : RouteValid (selWord B (cycSel A B g) ++ restWord B (cycSel A B g)) B (fun p => ord.getD p 0) :=
    (routeValid_selRoute B (cycSel A B g)).congr fun p hp => (hord p hp).symm
  obtain ⟨φ, hφ⟩ := routeMor_exists B (selWord B (cycSel A B g) ++ restWord B (cycSel A B g)) ord hnd hlen hv
  obtain ⟨-, -, hc, hs⟩ := routeMor_spec B (selWord B (cycSel A B g) ++ restWord B (cycSel A B g)) ord φ hnd hφ
  have hc' : ConjBy φ (selRoute B (cycSel A B g)) := hc.congr fun p hp => hord p hp
  -- the carried state
  have hzs : V.IsStructural (φ.comp (NMor.castSrc V (List.append_nil (cycW A B g)).symm
      ((NMor.id V (cycW A B g)).tensor (NMor.unitWord V (cycRest A B g))))) :=
    IsStructural.comp hs (IsStructural.castSrc _ (IsStructural.tensor (IsStructural.id (cycW A B g)) (isStructural_unitWord (cycRest A B g))))
  have hroute := cycRoute_identity A B g x (g x) (g (g x)) rfl rfl hx3 hx12 hx13 hx23 hsupp X Y Z rfl rfl rfl
  have hTω := ω_cycleCarried A B hl g hlet X Y Z hroute hlet' y hy φ (routeValid_selRoute B (cycSel A B g)) hc'
  have hST : S = ((NMor.id V A).tensor (φ.comp (NMor.castSrc V (List.append_nil (cycW A B g)).symm
      ((NMor.id V (cycW A B g)).tensor (NMor.unitWord V (cycRest A B g)))))).comp y := NMor.ω_injective (hS.trans hTω.symm)
  refine ⟨y, _, ?_, hzs, ?_, hST, swap X Z * swap X Y, hg', hlet', hy, ?_⟩
  · simp only [routeUnits]
    erw [hφ]
    rfl
  · simp only [cycW, List.length_map]
    exact cycK_le A B g hg
  · intro p q q' hp hq hq'
    have hv : ∀ u v : Fin (A ++ B).length, u = v → cycF A B g u = cycF A B g v := fun u v h => by rw [h]
    rcases hsupp p hp with h | h | h
    · rw [show q = X from Fin.ext (hq.trans (hv _ _ h)), show q' = Y from Fin.ext (hq'.trans (hv _ _ (congrArg g h))),
        Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hXY.symm hYZ]
    · rw [show q = Y from Fin.ext (hq.trans (hv _ _ h)), show q' = Z from Fin.ext (hq'.trans (hv _ _ (congrArg g h))),
        Perm.mul_apply, swap_apply_right, swap_apply_left]
    · rw [show q = Z from Fin.ext (hq.trans (hv _ _ h)),
        show q' = X from Fin.ext (hq'.trans (hv _ _ ((congrArg g h).trans hx3))), Perm.mul_apply,
        swap_apply_of_ne_of_ne hXZ.symm hYZ.symm, swap_apply_right]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
