module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyData
public import SymPlGH.Paper.Section14PlusDiscFamilyMcompStep

/-! The regrouping test governing the keys of a composite (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (andP andP_run notP notP_run)
open SymPlGH.Record.Direct.CoreProg (wordLens)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
    (ws W : Program I WordProgram eI programBits) (lens : Program I (List ℕ) eI LNB)
    (A B : Program I (TokParts P) eI (tokPartsBits P))
    (l : Program I (Option (List Item × List Item)) eI OLegsB)

/-- A regrouping needs a disc, a port without atoms, and a place for a cup at every target gap. -/
def keyMcompP : Program I Bool eI BB :=
  let dO := (projectFirst _ _).comp A
  let pO := (projectSecond _ _).comp ((projectSecond (optionBitEncoding (dtoksBits P)) _).comp B)
  let dT := (optionGetD (dtoksBits P) []).comp dO
  let pT := (optionGetD (dtoksBits P) []).comp pO
  let tT := (projectSecond ItemsB ItemsB).comp ((optionGetD LegsB ([], [])).comp l)
  let gaps := sGapsOKP CP ws W lens dT tT
  andP ((optionIsSome _).comp dO) (andP ((optionIsSome _).comp pO)
    (andP ((optionIsSome _).comp l) (andP (notP (atomTokP pT)) gaps)))

theorem keyMcompP_run (x : I) (sa sb : SNodeParts P) (na nb : NodeParts P)
    (hw : W.run x = Cat.plusProgram (ws.run x)) (hl : lens.run x = wordLens (W.run x))
    (ha : A.run x = sa.toks Cat (ws.run x)) (hb : B.run x = sb.toks Cat (ws.run x))
    (hra : NPRel Cat (ws.run x) sa na) (hrb : NPRel Cat (ws.run x) sb nb) :
    (keyMcompP CP ws W lens A B l).run x =
      match na.disc, nb.port, (l.run x).map Prod.snd with
      | some Δ, some t, some T => (by classical exact decide (t.atoms = 0 ∧ GapsOK Cat (ws.run x) Δ T))
      | _, _, _ => false := by
  classical
  simp only [keyMcompP, andP_run, notP_run, Program.comp_run, projectFirst_run, projectSecond_run,
    optionIsSome_run, ha, hb, SNodeParts.toks]
  rcases optRel_cases hra.1 with ⟨hd, hd'⟩ | ⟨d, d', hd, hd', hD⟩
  · simp [hd, hd']
  rcases optRel_cases hrb.2.2 with ⟨ht, ht'⟩ | ⟨t, t', ht, ht', hT⟩
  · simp [ht, ht', hd']
  cases he : l.run x with
  | none => simp [hd',ht']
  | some leg =>
    rw [sGapsOKP_run CP ws W lens _ _ x d hw (by rw [hl, hw]) (by simp [ha, SNodeParts.toks, hd]),
      atomTokP_run _ x t (by simp [hb, SNodeParts.toks, ht])]
    simp only [hd, hd', ht, ht', Option.isSome_some, Option.map_some, Option.getD_some,
      Program.comp_run, projectSecond_run, optionGetD_run, he, Bool.true_and, atoms_rel hT]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, sGapsOK_rel hD, decide_eq_true_iff]
    simp


end SymPlGH.Paper.Section14Composite
