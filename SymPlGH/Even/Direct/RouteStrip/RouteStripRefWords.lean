module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripRefAt
public import SymPlGH.Even.Direct.Typed.TypedWordTabs
public import SymPlGH.Even.Direct.Route.RouteTDKappaP
public import SymPlGH.Even.Direct.Route.RouteIslandDataL
public import SymPlGH.Even.Direct.Route.RouteOracleFitTD

/-!
# The strip words of the strip values read by reference

See Lemma 14.37, at the lifts of the letters (Lemmas 13.25 and 14.37).

The strip word of the typed copy of a node read in the untyped letters of its typed letters is the word of the untyped
letters of the node (`stripWord_typed`). A strip entry of the table of the route on a leg port whose target is a word
`F`, the port and `Fᵛ` carries the strip word of the letters of `F` (`RouteIslandC.stripOf_of_target`): its target is
`W`, the inner port and the reversed dual of `W` for the strip word `W`, the inner port of a leg port crossed by good
letters is the port, and the far letters of good letters are themselves. A condition at the word nodes at their right
lifts gives the shapes at the word nodes (`shapesAt_of_wordNodesFit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)

/-- **The strip word of the typed copy of a node is the word of the untyped letters of the node**, read in the untyped
letters of the typed letters. -/
theorem stripWord_typed (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (wl : Letter → Fin R₀.letters)
    (hwl : ∀ x l, wl (tl x l) = lo x) (P : DecoProgram) (j : ℕ) (l : H) :
    stripWord (typedDecoProgram T lo tl P) wl (typedAddr j l) true = (decoWordAt P j true).map fun t => lo t.1 := by
  unfold stripWord
  rw [decoWordAt_typed_true]
  have h := map_fst_typedDecoWord (T := T) (lo := lo) (tl := tl) hmate hdual P j l
  have h2 := map_un_typedWordAt T lo tl wl hwl ((P.word j).map Prod.fst) l
  rw [← h] at h2
  simp only [List.map_map] at h2
  rw [show (fun t : DecoLetter => wl t.1) = wl ∘ Prod.fst from rfl, h2]
  simp [decoWordAt, Function.comp_def]

end Typed

section Shapes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A condition at the word nodes at their right lifts gives the shapes at the word nodes.** -/
theorem shapesAt_of_wordNodesFit {Q : H → CExpr R₀.signature → ℕ → Prop} {Sh : CExpr R₀.signature → ℕ → Prop}
    (h : ∀ ρ J off, Q ρ J off → Sh J off) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (off : ℕ), WordNodesFit T X ws Q ρ c off → ShapesAt (R := R₀) Sh c off
  | ρ, .comp f g, off, hc => ⟨shapesAt_of_wordNodesFit h ρ f off hc.1, shapesAt_of_wordNodesFit h ρ g _ hc.2⟩
  | ρ, .tensor f g, off, hc => ⟨shapesAt_of_wordNodesFit h _ f off hc.1, shapesAt_of_wordNodesFit h ρ g _ hc.2⟩
  | ρ, .table _ _ _, off, hc => h ρ _ off hc
  | ρ, .identity _, off, hc => h ρ _ off hc
  | ρ, .cup _, off, hc => h ρ _ off hc
  | ρ, .cap _, off, hc => h ρ _ off hc
  | _, .occ _, _, _ => trivial
  | _, .read _, _, _ => trivial
  | _, .select _, _, _ => trivial

end Shapes

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)

/-- **A strip entry whose target is a word, the port and the dual word carries the strip word of the letters of the
word** (Lemma 14.37). -/
theorem stripOf_of_target {l : ℕ} {us vs F : Word}
    {e' : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)} (hl : D.stripL l = true)
    (he : table l us vs = some e') (hvs : vs = F ++ (us ++ WordNode.dualWord F)) :
    D.stripOf l us vs = some (F.map C.lo) := by
  obtain ⟨W, hg, hW, hleg, hv, -⟩ := D.strip l us vs e' hl he
  rw [D.innerPort_leg hleg W, hvs] at hv
  simp only [List.map_append] at hv
  have hlen := congrArg List.length hv
  have e3 : ∀ (a b c : List (Fin (2 * names.length))), (a ++ (b ++ c)).length = a.length + (b.length + c.length) :=
    fun a b c => by simp
  erw [e3, e3] at hlen
  simp only [List.length_map, List.length_reverse, WordNode.dualWord] at hlen
  erw [List.length_map, List.length_map, List.length_reverse, List.length_map] at hlen
  have hWF : W.length = F.length := by omega
  have hl1 : (W.map D.far).length = (F.map C.lo).length := by
    erw [List.length_map, List.length_map]
    exact hWF
  have h1 : W.map D.far = F.map C.lo := (List.append_inj hv hl1).1
  have h2 : W.map D.far = W := by
    conv_rhs => rw [← List.map_id W]
    exact List.map_congr_left fun a ha => D.gateLaws.far_good a (hg a ha)
  rw [hW, ← h2, h1]
  exact rfl

end RouteIslandC

end Route

end SymPlGH.Record.Direct
