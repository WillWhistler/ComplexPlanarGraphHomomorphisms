module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesCloseBlocks
public import SymPlGH.Paper.Section14RecordMoveShadedSetup
public import SymPlGH.Paper.Section14RecordMoveShadedInvFacesShape
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesShape
public import SymPlGH.Paper.Section14OpenUnmarkedPlace

/-!
# A record of the run where the shaded bigon applies (Lemma 14.9(a), proof of Lemma 14.23)

At a record of the run where the shaded bigon applies at the dart `d`, the record describes an unmarked state with a
black bigon at the dart `sbE₁ d` of the shore `L`, and the marks are placed at a white corner of the outer face
(`SbAt`, `sbAt_of_holds`). When both faces across the bigon are inner, the normal form of the lifted state for the
bigon has its data, fresh names and invariant, and the removed crossings stand in blocks of the merged reading before
the normal forms (`SbInner`, `SbAt.innerFaces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Spot

variable (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A record of the run where the shaded bigon applies at the dart `d`**, with the unmarked state `st` it describes
(enumeration `e` of the darts, outer face `ds`), the marks placed at the corner `c`, and the black bigon of the state
at the dart `e₀` of the shore `L`. -/
structure SbAt (r : Record) (d : ℕ) (nm : Naming) {D : Type} [Fintype D] [DecidableEq D]
    (e : D ≃ Fin r.graph.count) (st : OState D) (ds : List D) (c e₀ : D) : Prop where
  den : DenotesE Kt K r nm e st
  uinv : UInv Kt letters decs PM st
  clean : st.Clean
  run : RunInv K r
  forms : r.FormsSound K Kt
  on : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)
  stage : StageInv K letters r
  pieces : st.pieces = [.face ds]
  spot : LiftSpot st ds c
  bigon : BigonAt st.S st.OuterP e₀
  black : st.C.faceColour e₀ = true
  shore : st.C.shore e₀ = false
  dart : (e e₀).val = r.graph.sbE₁ d
  shape : SBShape r d
  faceShape : SBFaceShape r d
  lt : d < r.graph.count
  F_lt : r.graph.F d < r.graph.count
  RR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x
  R₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d
  R₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d

/-- **The shaded bigon with both faces across it inner**: the data of the normal form of the lifted state for the
bigon, with fresh names and the invariant, and the removed crossings in blocks of the merged reading before the
normal forms. -/
structure SbInner (r : Record) (d : ℕ) (nm : Naming) {D : Type} [Fintype D] [DecidableEq D]
    (e : D ≃ Fin r.graph.count) (st : OState D) (ds : List D) (c e₀ : D) (pl : BBPlan D) : Prop where
  base : SbAt Kt K letters decs PM r d nm e st ds c e₀
  out₁ : ¬ st.OuterP (st.S.right e₀)
  out₂ : ¬ st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀))
  move₁ : BigonAt ((st.liftAt c).bbNorm e₀).S ((st.liftAt c).bbNorm e₀).OuterP pl.e₁
  dat : BBData ((st.liftAt c).bbNorm e₀) pl
  fresh : BBFresh Kt ((st.liftAt c).bbNorm e₀) pl
  he : pl.e₁ = e₀
  inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀)
  blocks : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
    CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
      (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d)

end Spot

section Holds

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **A record of the run where the shaded bigon applies** describes an unmarked state with a black bigon at the dart
`sbE₁ d` of the shore `L`, with a place for the marks, and the value of the instance is `n^q` times the value of
that state. -/
theorem sbAt_of_holds {x : Input D} {r : Record} {d : ℕ} (hH : Holds D K Kt letters decs PM x r)
    (hA : Applies r .shadedBigon d) :
    ∃ (nm : Naming) (Dt : Type) (_ : Fintype Dt) (_ : DecidableEq Dt) (e : Dt ≃ Fin r.graph.count) (st : OState Dt)
      (ds : List Dt) (c e₀ : Dt), SbAt Kt K letters decs PM r d nm e st ds c e₀ ∧
        value D x = (n : ℂ) ^ r.q * uvalue Kt st := by
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, hval⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨x₀, hbig, hcol, hsh, he₀⟩ := bbAt_of_applies hde hu hA
  have hd' := hde
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, -, ⟨ds, hp, -⟩, -⟩, -⟩ := hd'
  obtain ⟨c, spot⟩ := exists_spot hu hp
  obtain ⟨hRR, hFlt⟩ := sb_RR_of_denotes hde
  have hdc : d < r.graph.count := hA.1
  have hFd : r.graph.F d < r.graph.count := hFlt d hdc
  have h₁ : r.graph.sbE₁ d < r.graph.count := by
    unfold DartCode.sbE₁; split
    · exact hFd
    · exact hdc
  have h₂ : r.graph.sbE₂ d < r.graph.count := hFlt _ h₁
  exact ⟨nm, Dt, inferInstance, inferInstance, e, st, ds, c, x₀,
    { den := hde, uinv := hu, clean := hcl, run := hrun, forms := hfs, on := hon, stage := hrun.stageInv hon,
      pieces := hp, spot := spot, bigon := hbig, black := hcol, shore := hsh, dart := he₀,
      shape := sbShape_of_denotes hde hu hrun hA, faceShape := sbFaceShape_of_denotes hde hu hrun hA,
      lt := hdc, F_lt := hFd, RR := hRR, R₁ := (hRR _ h₁).2, R₂ := (hRR _ h₂).2 }, hval⟩

end Holds

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- **The valid case of the shaded bigon** at the place of the marks. -/
theorem valid (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) : ∃ k : SBCase D, SBCase.Valid Kt st c e₀ k :=
  SBCase.exists_valid h.uinv h.pieces h.spot h.bigon h.black h.shore

/-- **Both faces across the bigon inner**: the normal form of the lifted state for the bigon has its data, fresh names
and invariant, and the removed crossings stand in blocks of the merged reading before the normal forms. -/
theorem innerFaces (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) (h₁ : ¬ st.OuterP (st.S.right e₀))
    (h₂ : ¬ st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀))) :
    ∃ pl : BBPlan D, SbInner Kt K letters decs PM r d nm e st ds c e₀ pl := by
  have hst := OState.openInv_liftAt h.uinv h.pieces h.spot
  have mv : BigonAt (st.liftAt c).S (st.liftAt c).OuterP e₀ := h.bigon
  have inv₁ := hst.inv.bbNorm mv h.black h₁ h₂
  obtain ⟨pl₀, hpl₀, dat₀⟩ := hst.inv.bb_data mv h.black h₁ h₂ h.shore
  obtain ⟨pl, hpl, dat, fresh⟩ := BBFresh.exists_of_supply inv₁ dat₀ hst.supply
  have he : pl.e₁ = e₀ := by rw [hpl, hpl₀]
  have move₁ : BigonAt ((st.liftAt c).bbNorm e₀).S ((st.liftAt c).bbNorm e₀).OuterP pl.e₁ := by
    rw [he]
    exact mv
  refine ⟨pl, h, h₁, h₂, move₁, dat, fresh, he, inv₁, ?_⟩
  exact Record.sb_closeBlocks_of h.den h.uinv h.pieces h.spot h.run h.stage dat inv₁ he h.dart h.shape
    (Record.sb_reading₀_keySide_nodup h.run h.shape h.faceShape h.lt h.F_lt h.RR)
    (Record.sb_reading₀_stub_sides h.den h.uinv h.pieces h.spot h.run h.stage dat inv₁ he h.dart h.shape
      h.faceShape h.lt h.F_lt h.RR)

end SbAt

end SymPlGH.Paper.Section14Record
