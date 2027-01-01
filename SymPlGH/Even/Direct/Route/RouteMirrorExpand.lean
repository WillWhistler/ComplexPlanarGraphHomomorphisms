module

public import SymPlGH.Even.Direct.Route.RouteMirrorLabels
public import SymPlGH.Even.Direct.CExprMapSig
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Even.Direct.RouteStrip.RouteStripGateReads
public import SymPlGH.Even.Direct.Core.CoreWalkMapSig

/-!
# The expansion of the mapped text over the table of the datum with mirrors

Lemma 14.37, read along the embedding of a datum into the datum with mirrors.

The expansion of the text with its coupons embedded into the datum with mirrors, over the embedded expansion of a
table `kept` (`CompressedExpansion.mapSig`), is its expansion over the expansion of the datum with mirrors at the table
`table` read there (`mirrorTable`), whenever every entry of `kept` is an entry of `table`: the entries are read along
the same embedding (`RecordDatum.toMirrors`), and so are the read cups and the caps of the words (`toMirrors_readCup`,
`toMirrors_wordCapAt`) (`expandVars_mirror_of_mapSig`). The coordinates of the word nodes of a node expanded over
an expansion are those over every expansion containing it (`wordCoords_eq_of_expand`), and the coordinates of the
turn slots of the text read on the mapped word nodes are the reader slots of their expansions over the datum with
mirrors (`pushSig_turnCoords_mirror`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (hd : ∀ a, lo (dualLetter a) = R.withMirrors.dual (lo a))
  (rail : Letter → Bool) (kept table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo)))
  (ws : WordProgram)

include hdual in
/-- **The expansion of the mapped text over the embedded kept table is its expansion over the table with mirrors**,
when every entry of the kept table is an entry of the table. -/
theorem expandVars_mirror_of_mapSig (hk : ∀ l u v e, kept l u v = some e → table l u v = some e) :
    ∀ (c : CExpr R.withMirrors.signature) (r : (Σ u v, OExpr R.withMirrors.signature u v) × List ℕ),
      CExpr.expandVars (CompressedExpansion.mapSig R.embedIdx R.input_embedIdx R.output_embedIdx
        (datumExpansionAt lo hdual rail kept)) ws c = some r →
      CExpr.expandVars (datumExpansionAt (R := R.withMirrors) lo hd rail (mirrorTable lo table)) ws c = some r
  | .occ _, _, h => h
  | .read _, _, h => h
  | .identity _, _, h => h
  | .select _, _, h => h
  | .table l s t, r, h => by
      show (mirrorTable lo table l (portWordAt ws s) (portWordAt ws t)).map _ = _
      have h' : ((kept l (portWordAt ws s) (portWordAt ws t)).map R.toMirrors).map
          (fun e => ((⟨_, _, e⟩ : Σ u v, OExpr R.withMirrors.signature u v), ([] : List ℕ))) = some r := h
      unfold mirrorTable
      cases hke : kept l (portWordAt ws s) (portWordAt ws t) with
      | none => rw [hke] at h'; exact absurd h' (by simp)
      | some e =>
          rw [hk l _ _ e hke]
          rw [hke] at h'
          exact h'
  | .cup q, r, h => by
      have h' : (some (R.toMirrors (readCup lo (letterCupOf lo hdual) (portWordAt ws q)))).map
          (fun e => ((⟨_, _, e⟩ : Σ u v, OExpr R.withMirrors.signature u v), ([] : List ℕ))) = some r := h
      rw [toMirrors_readCup lo hdual hd] at h'
      exact h'
  | .cap q, r, h => by
      have h' : (some (R.toMirrors (wordCapAt lo (letterCapOf lo hdual) rail (portWordAt ws q)))).map
          (fun e => ((⟨_, _, e⟩ : Σ u v, OExpr R.withMirrors.signature u v), ([] : List ℕ))) = some r := h
      rw [toMirrors_wordCapAt lo hdual hd rail] at h'
      exact h'
  | .comp a b, r, h => by
      simp only [CExpr.expandVars] at h ⊢
      cases ha : CExpr.expandVars (CompressedExpansion.mapSig R.embedIdx R.input_embedIdx R.output_embedIdx
        (datumExpansionAt lo hdual rail kept)) ws a with
      | none => rw [ha] at h; simp at h
      | some ra =>
          cases hb : CExpr.expandVars (CompressedExpansion.mapSig R.embedIdx R.input_embedIdx R.output_embedIdx
            (datumExpansionAt lo hdual rail kept)) ws b with
          | none => rw [ha, hb] at h; simp at h
          | some rb =>
              rw [ha, hb] at h
              rw [expandVars_mirror_of_mapSig hk a ra ha, expandVars_mirror_of_mapSig hk b rb hb]
              exact h
  | .tensor a b, r, h => by
      simp only [CExpr.expandVars] at h ⊢
      cases ha : CExpr.expandVars (CompressedExpansion.mapSig R.embedIdx R.input_embedIdx R.output_embedIdx
        (datumExpansionAt lo hdual rail kept)) ws a with
      | none => rw [ha] at h; simp at h
      | some ra =>
          cases hb : CExpr.expandVars (CompressedExpansion.mapSig R.embedIdx R.input_embedIdx R.output_embedIdx
            (datumExpansionAt lo hdual rail kept)) ws b with
          | none => rw [ha, hb] at h; simp at h
          | some rb =>
              rw [ha, hb] at h
              rw [expandVars_mirror_of_mapSig hk a ra ha, expandVars_mirror_of_mapSig hk b rb hb]
              exact h

include hdual in
/-- **The coordinates of the turn slots of the text, read on the word nodes over the datum with mirrors, are the reader
slots of their expansions there** (Lemma 14.34): a word node over the datum with mirrors is the map of a word
node of the text, whose coordinates are the reader slots of its expansion (`turnCoords_wordNode`), and the map keeps
the reader slots (`Expr.readSlots_mapSig`). -/
theorem pushSig_turnCoords_mirror (hf : Function.Injective R.embedIdx) (laws₀ : R.Laws) :
    ∀ c : CExpr R.withMirrors.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R.withMirrors.signature u v}
      {ps : List ℕ}, CExpr.expandVars (datumExpansionAt (R := R.withMirrors) lo hd rail (mirrorTable lo kept)) ws c =
        some (E, ps) →
      pushSig R.embedIdx (turnCoords (datumExpansionAt lo hdual rail kept) (letterCupOf lo hdual) ws) c =
        readSlots E.2.2 := by
  intro c hc E ps hE
  have key : ∀ c₀ : CExpr R.signature, IsWordNode c₀ → ∀ r₀,
      CExpr.expandVars (datumExpansionAt lo hdual rail kept) ws c₀ = some r₀ →
      CExpr.expandVars (datumExpansionAt (R := R.withMirrors) lo hd rail (mirrorTable lo kept)) ws
        (CExpr.mapSig R.embedIdx c₀) = some (E, ps) →
      pushSig R.embedIdx (turnCoords (datumExpansionAt lo hdual rail kept) (letterCupOf lo hdual) ws)
        (CExpr.mapSig R.embedIdx c₀) = readSlots E.2.2 := by
    intro c₀ hc₀ r₀ h₀ h
    rw [pushSig_mapSig R.embedIdx hf]
    obtain ⟨⟨u₀, v₀, e₀⟩, p₀⟩ := r₀
    rw [turnCoords_wordNode _ _ ws (fun _ => rfl) (readSlots_readCup lo _ (forced_letterCupOf laws₀ lo hdual)) c₀ hc₀
      h₀]
    have h' := expandVars_mirror_of_mapSig lo hdual hd rail kept kept ws (fun _ _ _ _ h => h) _ _
      ((CExpr.expandVars_mapSig R.embedIdx R.input_embedIdx R.output_embedIdx _ ws c₀).trans
        (congrArg (Option.map _) h₀))
    have e := Option.some.inj (h.symm.trans h')
    rw [congrArg (fun r : (Σ u v, OExpr R.withMirrors.signature u v) × List ℕ => readSlots r.1.2.2) e]
    exact (Expr.readSlots_mapSig _ _ _ e₀).symm
  rcases c with _ | _ | ⟨l, s, t⟩ | w | q | q | _ | _ | _
  · exact hc.elim
  · exact hc.elim
  · obtain ⟨e', he', -⟩ := Option.map_eq_some_iff.mp hE
    obtain ⟨e, he, -⟩ := (mirrorTable_eq_some lo kept l _ _ e').mp he'
    exact key (.table l s t) trivial _
      (show (kept l (portWordAt ws s) (portWordAt ws t)).map _ = _ by rw [he]; rfl) hE
  · exact key (.identity w) trivial _ rfl hE
  · exact key (.cup q) trivial _ rfl hE
  · exact key (.cap q) trivial _ rfl hE
  · exact hc.elim
  · exact hc.elim
  · exact hc.elim

section Coords

variable {n : ℕ} {S : CouponSignature n} {X X' : CompressedExpansion S} (ws : WordProgram)

end Coords

end SymPlGH.Evaluation.Odd.Record
