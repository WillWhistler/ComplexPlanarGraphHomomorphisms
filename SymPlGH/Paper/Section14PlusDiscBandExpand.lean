module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Bands

/-!
# The expansion of a wrap of `D⁺` by a band (Lemma 14.51, a whole string wrapping a disc)

A construction (C2) of the family of discs of `D⁺` with the empty port and no crossing wraps a disc `Δ'` in a string
`X = x₁ ⋯ x_k` (a band). Its expansion is the expansion of a wrap by a band (`bandX`): the read cups of the letters nested
from the outside in beside the empty identity, the identities of `X` and of its dual, and the identities of `X` and of its
dual around the expansion of `Δ'` (`plusBand_expand`). Read in the signature with mirrors it is the expansion of the wrap
by the band with the read cups read with mirrors (`toMirrors_bandX`).

* `idsE_expand`, `cupPorts_expand`: the expansions of the identities and of the nested cups of the leaves of a string;
* `plusBandX`, `plusBand_expand`: **the expansion of a wrap (C2) of `D⁺` by a band with the empty port and no crossing**;
* `mapSig_bandX`, `toMirrors_plusBandX`: the expansion of a wrap by a band read in another signature.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S S' : CouponSignature n} {ι : Type} {fa fb : ι → Fin n}

/-- **A wrap by a band whose dual identities are on an equal word** is the expansion of the wrap by the band. -/
theorem bandX_sigma_of_right (rc : ∀ x, Expr S [] [fa x, fb x]) (Xs : List ι) {w : List (Fin n)} (Y : Expr S [] w)
    (r₀ : List (Fin n)) (hr : r₀ = bandRightW fb Xs) (h : bandLeftW fa Xs ++ r₀ = [] ++ bandCupW fa fb Xs) :
    (⟨[] ++ [], _, Expr.comp (Expr.tensor (Expr.id []) (bandCupE rc Xs)) (SymPlGH.Record.Direct.castSource h
      (Expr.comp (Expr.tensor (idsE (bandLeftW fa Xs)) (idsE r₀))
        (Expr.tensor (idsE (bandLeftW fa Xs)) (Expr.tensor Y (idsE r₀) : Expr S ([] ++ r₀) (w ++ r₀)))))⟩ :
      Σ u v, Expr S u v) = ⟨[], _, bandX rc Xs Y⟩ := by
  subst hr
  rfl

variable (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)

theorem mapSig_castSource' {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    Expr.mapSig f hin hout (SymPlGH.Record.Direct.castSource h e) =
      SymPlGH.Record.Direct.castSource h (Expr.mapSig f hin hout e) := by
  subst h
  rfl

theorem mapSig_idsE : ∀ w : List (Fin n), Expr.mapSig f hin hout (idsE (S := S) w) = idsE w
  | [] => rfl
  | [_] => rfl
  | a :: a' :: w => by
      show Expr.tensor (Expr.id [a]) (Expr.mapSig f hin hout (idsE (a' :: w))) = _
      rw [mapSig_idsE (a' :: w)]
      rfl

theorem mapSig_bandCupE (rc : ∀ x, Expr S [] [fa x, fb x]) :
    ∀ Xs : List ι, Expr.mapSig f hin hout (bandCupE rc Xs) = bandCupE (fun x => Expr.mapSig f hin hout (rc x)) Xs
  | [] => rfl
  | [_] => rfl
  | x :: x' :: X => by
      show Expr.comp (Expr.mapSig f hin hout (rc x)) (Expr.tensor (Expr.id [fa x])
        (Expr.tensor (Expr.mapSig f hin hout (bandCupE rc (x' :: X))) (Expr.id [fb x]))) = _
      rw [mapSig_bandCupE rc (x' :: X)]
      rfl

/-- **The expansion of a wrap by a band read in another signature** is the expansion of the wrap by the band with the
read cups read in that signature. -/
theorem mapSig_bandX (rc : ∀ x, Expr S [] [fa x, fb x]) (Xs : List ι) {w : List (Fin n)} (Y : Expr S [] w) :
    Expr.mapSig f hin hout (bandX rc Xs Y) =
      bandX (fun x => Expr.mapSig f hin hout (rc x)) Xs (Expr.mapSig f hin hout Y) := by
  show Expr.comp (Expr.tensor (Expr.id []) (Expr.mapSig f hin hout (bandCupE rc Xs)))
    (Expr.mapSig f hin hout (SymPlGH.Record.Direct.castSource _ _)) = _
  rw [mapSig_castSource', mapSig_bandCupE]
  simp only [Expr.mapSig, mapSig_idsE]

end Generic

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **The expansion of a wrap of `D⁺` by a band** `Xs` round the expansion `ed` of the wrapped disc: the read cups of
the letters nested from the outside in beside the empty identity, the identities of the band and its dual, and the
identities of the band and its dual around `ed`. -/
abbrev plusBandX (Xs : List Letter) {vd : List (Fin (plusRD X R ex).letters)}
    (ed : OExpr (plusRD X R ex).signature [] vd) :
    OExpr (plusRD X R ex).signature []
      (bandLeftW (plusLo X R ex) Xs ++ (vd ++ bandRightW (fun x => plusLo X R ex (dualLetter x)) Xs)) :=
  bandX (fa := plusLo X R ex) (fb := fun x => plusLo X R ex (dualLetter x)) (plusRC X R ex) Xs ed

/-- **The expansion of a wrap of `D⁺` by a band read in the signature with mirrors** is the expansion of the wrap by
the band with the read cups read with mirrors. -/
theorem toMirrors_plusBandX (Xs : List Letter) {vd : List (Fin (plusRD X R ex).letters)}
    (ed : OExpr (plusRD X R ex).signature [] vd) :
    (plusRD X R ex).toMirrors (plusBandX X R ex Xs ed) =
      bandX (fa := plusLo X R ex) (fb := fun x => plusLo X R ex (dualLetter x))
        (fun x => (plusRD X R ex).toMirrors (plusRC X R ex x)) Xs ((plusRD X R ex).toMirrors ed) :=
  mapSig_bandX _ _ _ _ Xs ed

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)

theorem plus_portWord_leaf (a : Letter) (ha : a ∈ Cat.letters) :
    portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, false) = [a] := by
  simp [portWordAt, PlusCatalogue.word_leafAddr Cat ws a ha]

theorem plus_portWord_leafDual (a : Letter) (ha : a ∈ Cat.letters) :
    portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true) = [dualLetter a] := by
  simp [portWordAt, PlusCatalogue.word_leafAddr Cat ws a ha, WordNode.dualWord]

/-- The expansion of the identities of the leaves of a string of listed letters. -/
theorem plus_idPorts_expand : ∀ w : List Letter, (∀ a ∈ w, a ∈ Cat.letters) →
    CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)) =
      some (⟨w.map (plusLo X R ex), w.map (plusLo X R ex), idsE (w.map (plusLo X R ex))⟩, [])
  | [], _ => expandVars_identity_of _ (by simp [portWordAt, PlusCatalogue.word_emptyAddr])
  | [a], h => expandVars_identity_of (Xe := plusX X R ex) (wp := Cat.plusProgram ws) (Cat.leafAddr ws a, false)
      (w := [plusLo X R ex a]) (by rw [plus_portWord_leaf X R ex Cat ws a (h a (by simp))]; rfl)
  | a :: a' :: w, h => by
      have iA := expandVars_identity_of (Xe := plusX X R ex) (wp := Cat.plusProgram ws) (Cat.leafAddr ws a, false)
        (w := [plusLo X R ex a]) (by rw [plus_portWord_leaf X R ex Cat ws a (h a (by simp))]; rfl)
      have ih := plus_idPorts_expand (a' :: w) (fun b hb => h b (List.mem_cons_of_mem _ hb))
      exact expandVars_tensor_of iA ih

/-- The expansion of the cup of a listed letter is its read cup. -/
theorem plus_cup_expand (x : Letter) (hx : x ∈ Cat.letters) :
    CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (.cup (Cat.leafAddr ws x, false)) =
      some (⟨[], [plusLo X R ex x, plusLo X R ex (dualLetter x)], plusRC X R ex x⟩, []) := by
  simp only [CExpr.expandVars]
  rw [plus_portWord_leaf X R ex Cat ws x hx]
  rfl

/-- **The expansion of the nested cups of the leaves of a band** is the nested read cups of its letters. -/
theorem plus_cupPorts_expand : ∀ Xs : List Letter, Xs ≠ [] → (∀ a ∈ Xs, a ∈ Cat.letters) →
    CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Xs)) =
      some (⟨[], bandCupW (plusLo X R ex) (fun x => plusLo X R ex (dualLetter x)) Xs,
        bandCupE (plusRC X R ex) Xs⟩, [])
  | [], hne, _ => absurd rfl hne
  | [x], _, h => plus_cup_expand X R ex Cat ws x (h x (by simp))
  | x :: x' :: Xs, _, h => by
      have iA := expandVars_identity_of (Xe := plusX X R ex) (wp := Cat.plusProgram ws) (Cat.leafAddr ws x, false)
        (w := [plusLo X R ex x]) (by rw [plus_portWord_leaf X R ex Cat ws x (h x (by simp))]; rfl)
      have iD := expandVars_identity_of (Xe := plusX X R ex) (wp := Cat.plusProgram ws) (Cat.leafAddr ws x, true)
        (w := [plusLo X R ex (dualLetter x)]) (by rw [plus_portWord_leafDual X R ex Cat ws x (h x (by simp))]; rfl)
      have ih := plus_cupPorts_expand (x' :: Xs) (List.cons_ne_nil _ _) (fun b hb => h b (List.mem_cons_of_mem _ hb))
      exact expandVars_comp_of (plus_cup_expand X R ex Cat ws x (h x (by simp)))
        (expandVars_tensor_of iA (expandVars_tensor_of ih iD)) rfl


/-- The right letters of a band are the letters of its dual string. -/
theorem plus_dualStr_map (Xs : List Letter) :
    (dualStr (plusKinds Cat ws) Xs).map (plusLo X R ex) = bandRightW (fun x => plusLo X R ex (dualLetter x)) Xs := by
  rw [bandRightW_eq_reverse]
  simp [dualStr, plusKinds, List.map_reverse, dualLetter]

set_option maxHeartbeats 4000000 in
/-- **The expansion of a wrap (C2) of `D⁺` by a band with the empty port and no crossing** (Lemma 14.51, a whole
string wrapping a disc): for a nonempty string `Xs` of listed letters with listed duals, the wrapped disc expands to an
expression `ed` from the empty word, and the wrap expands to `plusBandX Xs ed`. -/
theorem plusBand_expand (Xs : List Letter) (hne : Xs ≠ [])
    (hXs : ∀ a ∈ Xs, a ∈ Cat.letters ∧ dualLetter a ∈ Cat.letters)
    (d : Disc Letter (Section14Composite.Piece (plusDataAt X R ex)))
    {u v : List (Fin (plusRD X R ex).letters)} {e' : OExpr (plusRD X R ex).signature u v} {ps' : List ℕ}
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws)
      (flatten Cat ws ((Disc.wrap [] Xs (.ident Xs) d).term (plusKinds Cat ws))) = some (⟨u, v, e'⟩, ps')) :
    ∃ (vd : List (Fin (plusRD X R ex).letters)) (ed : OExpr (plusRD X R ex).signature [] vd) (pd : List ℕ),
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws) (flatten Cat ws (d.term (plusKinds Cat ws))) =
        some (⟨[], vd, ed⟩, pd) ∧
      (⟨u, v, e'⟩ : Σ u v, OExpr (plusRD X R ex).signature u v) = ⟨[], _, plusBandX X R ex Xs ed⟩ := by
  have hT : flatten Cat ws ((Disc.wrap [] Xs (.ident Xs) d).term (plusKinds Cat ws)) =
      .comp (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws []))
          (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws Xs)))
        (.comp (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws Xs))
            (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) Xs))))
          (.tensor (Cat.idPorts ws (Section14Composite.leafPorts Cat ws Xs))
            (.tensor (flatten Cat ws (d.term (plusKinds Cat ws)))
              (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr (plusKinds Cat ws) Xs)))))) := rfl
  rw [hT] at he
  have hL : ∀ a ∈ Xs, a ∈ Cat.letters := fun a ha => (hXs a ha).1
  have hLd : ∀ a ∈ dualStr (plusKinds Cat ws) Xs, a ∈ Cat.letters := by
    intro a ha
    simp only [dualStr, List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact (hXs b hb).2
  have iE := plus_idPorts_expand X R ex Cat ws [] (by simp)
  have iL := plus_idPorts_expand X R ex Cat ws Xs hL
  have iR := plus_idPorts_expand X R ex Cat ws _ hLd
  have iC := plus_cupPorts_expand X R ex Cat ws Xs hne hL
  obtain ⟨u₁, m₁, w₁, eA, eR, pA, pR, hA, hR, -, -⟩ := expandVars_comp_inv he
  obtain ⟨m₁', m₂, w₂, eB, eW, pB, pW, hB, hW, -, -⟩ := expandVars_comp_inv hR
  obtain ⟨a₁, b₁, a₂, b₂, eI, eT, pI, pT, hI, hTt, hEW, -⟩ := expandVars_tensor_inv hW
  obtain ⟨ud, vd, uy, vy, ed, eY, pd, pY, hd, hY, hET, -⟩ := expandVars_tensor_inv hTt
  replace hB := (expandVars_tensor_of iL iR).symm.trans hB
  replace hI := iL.symm.trans hI
  replace hY := iR.symm.trans hY
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq] at hI hY hB
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hI
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hY
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hB
  have hW' := congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.1) hEW
  have hT' := congrArg (fun E : Σ u v, OExpr (plusRD X R ex).signature u v => E.1) hET
  simp only at hW' hT'
  subst hT'
  have hud : ud = [] := by
    have h := congrArg List.length hW'
    simp only [List.length_append] at h
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hud
  refine ⟨vd, ed, pd, hd, ?_⟩
  have hrX := plus_dualStr_map X R ex Cat ws Xs
  have hh : bandLeftW (plusLo X R ex) Xs ++ (dualStr (plusKinds Cat ws) Xs).map (plusLo X R ex) =
      [] ++ bandCupW (plusLo X R ex) (fun x => plusLo X R ex (dualLetter x)) Xs := by
    rw [hrX]
    exact bandW_eq _ _ Xs
  have hfwd := expandVars_comp_of (expandVars_tensor_of iE iC)
    (expandVars_comp_of (expandVars_tensor_of iL iR) (expandVars_tensor_of iL (expandVars_tensor_of hd iR)) rfl) hh
  have he' := he.symm.trans hfwd
  simp only [Option.some.injEq, Prod.mk.injEq] at he'
  exact he'.1.trans (bandX_sigma_of_right (plusRC X R ex) Xs ed _ hrX hh)

end SymPlGH.Paper.Section14Record
