module

public import SymPlGH.Even.Direct.Elim.ElimFrameRoute
public import SymPlGH.Even.Direct.Elim.ElimFrameCoupon

/-!
# The coupon nodes of a decorated replay in order for the typing at the twists of the frames

Lemmas 13.25 and 14.37, on the nodes of the elimination of Lemmas 14.34 and 14.37.

The instrumented node of a coupon vertex of a decorated replay, its frames placed after any base, is a coupon node:
its expression the occurrence of its coupon with the reads of its strand starts, its members the frames of its entering
runs, the unit at its leaving runs and at the read runs of some flags, no oracle values, and as starts the readers of
its leaving letters and the reads of the labels kept by a test that keeps the label of every flagged read run; a read
run of another label is a bend and continues its strand at its frame. So it is in order for the typing at the twists
of the frames (`elimInv_decoCoupon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section DecoCoupon

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (Tb : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R₀.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)

/-- The members of the runs of a node read off the decorations, their frames placed after `b`: the unit at a leaving
run whose decoration is the unit and at a read run, the frame of its run past `b` at every other run. -/
theorem getD_shift_nodePortsDeco (rdF : MacroState → ℕ × Bool → List Bool) (p : MacroState) (v : MacroVertex) (b : ℕ)
    (hlv : ∀ s ∈ v.2.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p)), s.2.2.1 = true → Dd.memOf p v s = .one)
    (k i : ℕ) (hk : k < v.2.length) (hi : i < (portSegsAt (Dd.segsAt p) (Dd.addrOf p) v.2[k]).length) :
    ((((nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF p v).map
      (List.map (AccTerm.shiftFrame b))).getD k []).getD i .one) =
      if ((portSegsAt (Dd.segsAt p) (Dd.addrOf p) v.2[k])[i]).2.2.1 then .one
      else if (rdF p v.2[k]).getD i false then .one
      else .frame ((((v.2.take k).map fun q => (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q).length).sum + i) + b) := by
  have hq : v.2[k]? = some v.2[k] := List.getElem?_eq_getElem hk
  have hs : (portSegsAt (Dd.segsAt p) (Dd.addrOf p) v.2[k])[i]? =
      some (portSegsAt (Dd.segsAt p) (Dd.addrOf p) v.2[k])[i] := List.getElem?_eq_getElem hi
  have hg := enterFrames_getD (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (rdF p) 0 v.2
    (runsDeco (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p v) v.2) k v.2[k] i _
    (forall₂_runsDeco (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p v) v.2) hq hs
  rw [runsDeco_getD (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p v) hq hs, Nat.zero_add] at hg
  have hmap : ∀ (ll : List (List AccTerm)), ((ll.map (List.map (AccTerm.shiftFrame b))).getD k []).getD i .one =
      AccTerm.shiftFrame b ((ll.getD k []).getD i .one) := by
    intro ll
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ll[k]? with
    | none => rfl
    | some ms =>
        simp only [Option.map_some, Option.getD_some, List.getElem?_map]
        cases ms[i]? with
        | none => rfl
        | some m => rfl
  rw [hmap]
  unfold nodePortsDeco
  rw [hg]
  split_ifs with h1 h2
  · rw [hlv _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hk, List.getElem_mem hi⟩) h1]
    rfl
  · rfl
  · rfl

/-- **The variables of a coupon node not of list one are those of its occurrence.** -/
theorem nVars_nodeExpr_coupon (p : MacroState) (v : MacroVertex) (l : ℕ) (hl : v.1 = .inl l)
    (h1 : NT.listOne l = false) (k : Fin R₀.signature.coupons)
    (hk : NT.occNode l (rowWord (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) v.2) = some k) :
    nVars (nodeExpr NT Tb p.1.1 (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (Dd.raOf p) v) =
      nVars (occExpr (S := R₀.signature) k) := by
  obtain ⟨kind, row⟩ := v
  simp only at hl
  subst hl
  simp [nodeExpr, h1, hk]

/-- **The node of a coupon vertex of a decorated replay is in order for the typing at the twists of the frames**
Lemmas 13.25 and 14.37, its frames placed after any base `b`: the vertex not of list one with the coupon `k` of empty
input and output the word of its row, its decorations at its leaving segments the unit, its starts
the readers of its leaving letters and the reads of the labels `qL` keeps, the unit at the read runs of the flags
`rdF`, which are read runs of kept labels, and the facts of `stOK_coupon` at the decorated replay. -/
theorem elimInv_decoCoupon {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H) (wp : CExpr R₀.signature → List ℕ)
    (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H)
    (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    (p : MacroState) (hP : (compressDeco Dd.progOf Dd.addrOf p).Plain)
    (empty : (compressWords Dd.progOf Dd.addrOf p).word (Dd.progOf p).length = [])
    (nodeMarks : MacroState → MacroVertex → StartMarks) (v : MacroVertex) (l : ℕ) (hl : v.1 = .inl l)
    (h1 : NT.listOne l = false) (k : Fin R₀.signature.coupons)
    (hk : NT.occNode l (rowWord (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) v.2) = some k)
    (hin : R₀.signature.input k = []) (hnd : v.2.Nodup)
    (hout : R₀.signature.output k = rowWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) v.2)
    (hseg : ∀ q ∈ v.2, segsLetters X.letterOf (compressDeco Dd.progOf Dd.addrOf p) (portSegsW (Dd.segsOf p) q) =
      portWordLetters X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) q)
    (hrr : ReadRunsRead (compressDeco Dd.progOf Dd.addrOf p) (Dd.segsAt p) (Dd.addrOf p)
      (compressWords Dd.progOf Dd.addrOf p) (readEnd (compressDeco Dd.progOf Dd.addrOf p)) (Dd.entOf p)
      (Dd.readFlags p) (startPieces Dd.progOf Dd.addrOf p) v.2)
    (hpieces : ∀ s ∈ startPieces Dd.progOf Dd.addrOf p,
      readPort (readEnd (compressDeco Dd.progOf Dd.addrOf p)) s ∈ v.2 →
      ReadCut X (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p)
        (fun q => X.letterOf ((portWordAt (compressWords Dd.progOf Dd.addrOf p) q).headD (0, false)))
        (readEnd (compressDeco Dd.progOf Dd.addrOf p)) s)
    (hslots : ∀ q ∈ v.2, SlotsAt T X (compressWords Dd.progOf Dd.addrOf p) wp (portAt (Dd.addrOf p) q))
    (hlv : ∀ s ∈ v.2.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p)), s.2.2.1 = true → Dd.memOf p v s = .one)
    (rdF : MacroState → ℕ × Bool → List Bool) (qL : ℕ × ℕ → Bool)
    (hrdF : ∀ k' i (hk : k' < v.2.length) (hi : i < (portSegsAt (Dd.segsAt p) (Dd.addrOf p) v.2[k']).length),
      (rdF p v.2[k']).getD i false = true → (Dd.readFlags p v.2[k']).getD i false = true ∧
        ∀ t, decoWordAt (compressDeco Dd.progOf Dd.addrOf p) ((portSegsAt (Dd.segsAt p) (Dd.addrOf p) v.2[k'])[i]).1
          ((portSegsAt (Dd.segsAt p) (Dd.addrOf p) v.2[k'])[i]).2.1 = [t] → qL t.2.1 = true)
    (hmk : nodeMarks p v = (couponMarks (compressDeco Dd.progOf Dd.addrOf p) 1
      (v.2.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p))) ++
        (readsMarks (compressDeco Dd.progOf Dd.addrOf p) (readEnd (compressDeco Dd.progOf Dd.addrOf p)) v.2
          (nVars (occExpr (S := R₀.signature) k)) (startPieces Dd.progOf Dd.addrOf p)).filter (fun m => qL m.1), []))
    (b : ℕ) :
    ElimInv T X (compressWords Dd.progOf Dd.addrOf p) wp st tw (compressDeco Dd.progOf Dd.addrOf p) (Dd.segsOf p)
      (Dd.addrOf p) (Dd.entOf p) (Dd.rrOf p)
      (v.2, (substW (AccTerm.shiftFrame b)
        (nodeW X NT Tb Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
          (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF)
          (nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
            (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
            (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
            (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail)
          (nodeCarriedOf X NT Tb Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
            (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
            (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT)) p v),
        nodeMarks p v)) := by
  have hexpr : nodeExprC NT Tb p.1.1 (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (Dd.raOf p)
      (decoCapOf NT Dd p) v = occExpr k := by
    obtain ⟨kind, row⟩ := v
    simp only at hl
    subst hl
    simp [nodeExprC, nodeExpr, h1, hk]
  have hturns : nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail p v =
      [] := by
    obtain ⟨kind, row⟩ := v
    simp only at hl
    subst hl
    rfl
  have hlen := forall₂_enterFrames (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (rdF p) 0 v.2 _
    (forall₂_runsDeco (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p v) v.2)
  have hlen' : List.Forall₂ (fun q m => m.length = (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q).length) v.2
      ((nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF p v).map (List.map (AccTerm.shiftFrame b))) := by
    rw [List.forall₂_map_right_iff]
    exact hlen.imp fun {q m} h => by rw [List.length_map]; exact h
  have he := elimInv_coupon T X (compressWords Dd.progOf Dd.addrOf p) wp st tw (compressDeco Dd.progOf Dd.addrOf p)
    (Dd.progOf p).length (Dd.addrOf p) (Dd.segsAt p) hmate hdual hP empty k hin v.2 hnd hout hseg (Dd.entOf p)
    (Dd.readFlags p) (fun _ => rfl) _ _ _ hrr hpieces qL (rdF p) hrdF _
    (fun k' i => (((v.2.take k').map fun q => (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q).length).sum + i) + b)
    hlen' (fun k' i hk' hi => getD_shift_nodePortsDeco Dd rdF p v b hlv k' i hk' hi) hslots (Dd.rrOf p)
    ((nodeCarriedOf X NT Tb Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p v).map
        fun e => (AccTerm.shiftFrame b e.1, e.2))
  rw [hmk]
  simp only [substW, nodeW, nodeExprReadsC, hexpr, hturns, List.map_nil]
  exact he

end DecoCoupon

end SymPlGH.Record.Direct
