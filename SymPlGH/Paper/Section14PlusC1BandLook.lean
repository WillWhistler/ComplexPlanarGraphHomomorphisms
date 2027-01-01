module

public import SymPlGH.Paper.Section14PlusC1BandComp
public import SymPlGH.Paper.Section14PlusC1CupLook

/-!
# The letter of `D⁺` of a letter of the cup of a wrap by one band (Lemma 14.36)

`bandLook rows Q i`: the letter of `D⁺` of the letter number `i` of the cup at the path `Q`, read at the first row at
`Q`. At the root, for a wrap by one band of the family of the disc with seams at the position `p`, whose cup stands at
`p ++ [compL, tens_r]`, the letter read at the rows of the root is taken by the letter map of `D⁺` to the letter `2 i`
of the cup of the wrap in the written-out disc, and it is a letter of a cup of `D⁺` of a node of the program with the
letter `i` of the string of the wrap there (`bandLook_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- **The letter of `D⁺` of the letter number `i` of the cup at the path `Q`**, read at the first row at `Q`. -/
def bandLook (rows : List CupRow) (Q : List Step) (i : ℕ) : ℕ × ℕ :=
  ((rows.find? fun c => decide (c.1 = Q)).map fun c => (c.2.2.1, bandSt c + i)).getD (0, 0)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

set_option maxHeartbeats 1600000 in
/-- **The letter of `D⁺` of a letter of the cup of a wrap by one band of the family of the root**: taken by the letter
map of `D⁺` to the letter `2 i` of the cup of the wrap in the written-out disc of the root, and a letter of a cup of
`D⁺` of a node of the program with the letter `i` of the string of the wrap there. -/
theorem bandLook_spec
    (hcupW : ∀ (i p : ℕ), (r.exprs[i]? = some (ENode.cup p) ∨ ∃ a n, r.exprs[i]? = some (ENode.placeCup p a n)) →
      p < r.program.length)
    (hshape : ExprsTgtShape r.exprs) (hB : Backward r.program) (hwt : r.WellTyped K) (hlin : r.ExprsLinear)
    (hw : WrapNodeAt Cat K r r.rootNode 0)
    {Δ : Disc Letter (Piece P)} (hΔ : (Record.partsAt' Cat leg cands K r r.rootNode).disc = some Δ)
    {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : (Record.letterEs' Cat K r leg cands (Record.c1Ext Cat K r leg cands) r.rootNode 0).1.Pairwise
      (CoverApart extCov))
    (hone : ∀ base oT args x, extMap base oT rotOneTag args x = extMapOne base oT rotOneTag args x)
    {Xs : Word} {da : Disc Letter (Piece P)} {p : List Step}
    (hf : (Disc.wrap [] Xs (.ident Xs) da, p) ∈ Δ.family) {i : ℕ} (hi : i < Xs.length) :
    Record.letterMapD' Cat K r leg cands (Record.c1Ext Cat K r leg cands) extMap
        (flatten Cat r.program (Δ.term (plusKinds Cat r.program)))
        (bandLook (Record.bandRows Cat K r leg cands r.rootNode 0).1 (p ++ [Step.compL, Step.tens_r]) i) =
      (compressedBase (flatten Cat r.program (Δ.term (plusKinds Cat r.program))) (p ++ [Step.compL, Step.tens_r]) 0 +
        2 * i, 0) ∧
    ∃ w b, ((bandLook (Record.bandRows Cat K r leg cands r.rootNode 0).1 (p ++ [Step.compL, Step.tens_r]) i).1,
        CExpr.cup (w, b)) ∈ leavesFrom (Record.plusD Cat K r) 0 ∧ w < Cat.n0 r.program ∧
      (portWordAt (Cat.plusProgram r.program) (w, b))[
        (bandLook (Record.bandRows Cat K r leg cands r.rootNode 0).1 (p ++ [Step.compL, Step.tens_r]) i).2]? =
        some Xs[i] := by
  set Q := p ++ [Step.compL, Step.tens_r] with hQ
  set rows := (Record.bandRows Cat K r leg cands r.rootNode 0).1 with hrows
  have hbc : BCup Δ Q Xs := BCup.of_family Δ hf
  obtain ⟨c0, hc0, hc0Q⟩ := (Record.bandRows_complete Cat K r leg cands hshape r.rootNode 0).1 Δ hΔ Q Xs hbc
  have hfind : (rows.find? fun c => decide (c.1 = Q)).isSome := by
    rw [List.find?_isSome]; exact ⟨c0, hc0, by simp [hc0Q]⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hfind
  have hcm : c ∈ rows := List.mem_of_find?_eq_some hc
  have hcQ : c.1 = Q := by simpa using List.find?_some hc
  have hlook : bandLook rows Q i = (c.2.2.1, bandSt c + i) := by simp [bandLook, hc]
  obtain ⟨S, hS, hcov, hT⟩ :=
    (Record.bandRows_sound Cat K r leg cands hcupW hshape hB hwt hlin r.rootNode 0 hw).1 Δ hΔ c hcm
  rw [hcQ] at hS
  have eS : S = Xs := by
    have h1 := BCup.sub (K := plusKinds Cat r.program) hS
    have h2 := BCup.sub (K := plusKinds Cat r.program) hbc
    rw [h1] at h2
    exact cup_piece_inj (Term.atom.inj (Option.some.inj h2))
  subst eS
  rw [hlook]
  obtain ⟨e, he, hep, hec⟩ := hcov i hi
  refine ⟨?_, ?_⟩
  · refine letterMapD'_eq_of_apart Cat K r leg cands _ extMap hext _ hap he ?_
    rw [BandCov.letterAt _ _ hone hec, hep, hcQ]
  · obtain ⟨w, b, hl, hlt, hword⟩ := hT (List.ne_nil_of_length_pos (by omega))
    exact ⟨w, b, hl, hlt, by rw [hword i hi, List.getElem?_eq_getElem hi]⟩

end SymPlGH.Paper.Section14Composite
