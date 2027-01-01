module

public import SymPlGH.Even.Direct.Cut.CutPieceSlots
public import SymPlGH.Even.Direct.Cut.CutSlotsFree
public import SymPlGH.Even.Direct.Route.RouteMergedRailLifts
public import SymPlGH.Even.Direct.StretchPure
public import SymPlGH.Even.Direct.Cut.CutTableShapes

/-!
# The slots of the merged values at the keys with rails

Lemmas 14.22, 14.23, 14.36 and 14.37 (the rails are put back into the values of the keys).

The slots of a term along one path are its decorated letters with their values (`slots_of_pathTerm`), so a stretch of
a node along one path has the slots of the node between its places (`slots_refSliceM`). At a key whose pieces are pure
and cut alike with the read items and the segments (`KeyTriples`), the merged value has, piece by piece, the slots of
the read items off the rails and their letters on the rails (`forall₂_slotOff_pieces`): a stretch on the rails is read
from the program under the unit, with the letters of the items; a stretch off the rails carries a part, whose
reference is the run of the values of its segment, which has the slots of the items.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.Algorithm.Bands
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The slots of terms along one path -/

section PathSlots

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G)

/-- The slot of a letter with its value. -/
def valueSlot (x : (Letter × (ℕ × ℕ)) × G) : SlotItem R G := .inr (x.1.1, x.1.2, x.2)

/-- The slots of a concatenation of terms are the concatenated slots. -/
theorem slots_catTerms : ∀ l : List (DecoSel R G), DecoSel.slots P dv (catTerms l) = l.flatMap (DecoSel.slots P dv)
  | [] => rfl
  | x :: l => by
      simp only [catTerms, DecoSel.slots, slots_catTerms l, List.flatMap_cons]

/-- **The slots of a term along one path are its decorated letters with their values.** -/
theorem slots_of_pathTerm : ∀ σ : DecoSel R G, PathTerm σ →
    DecoSel.slots P dv σ = ((expandM P σ).map (letterValue dv)).map valueSlot
  | .lit s, h => by
      change s = [] at h
      subst h
      rfl
  | .ref j x b, _ => by
      simp only [DecoSel.slots, expandM, List.map_map]
      rfl
  | .cat x y, h => by
      simp only [DecoSel.slots, expandM, List.map_append, slots_of_pathTerm x h.1, slots_of_pathTerm y h.2]
  | .dupRef _ _ _ _, h => h.elim

/-- A path term has no repeated reference. -/
theorem noDupRef_of_pathTerm {M : Type} : ∀ σ : DecoSel R M, PathTerm σ → NoDupRef σ
  | .lit _, _ => trivial
  | .ref _ _ _, _ => trivial
  | .cat x y, h => ⟨noDupRef_of_pathTerm x h.1, noDupRef_of_pathTerm y h.2⟩
  | .dupRef _ _ _ _, h => h.elim

/-- **A stretch of a node along one path has the slots of the node between its places.** -/
theorem slots_refSliceM (i : ℕ) (x : G) (b : Bool) (s e : ℕ) :
    DecoSel.slots P dv (refSliceM (R := R) P dv i x b s e) =
      ((DecoSel.slots P dv (.ref i x b : DecoSel R G)).drop s).take (e - s) := by
  rw [slots_of_pathTerm P dv _ (pathTerm_refSliceM P dv i x b s e), expandM_refSliceM,
    slots_of_pathTerm P dv (.ref i x b : DecoSel R G) trivial]
  simp only [expandM, List.map_drop, List.map_take]

end PathSlots

/-! ## Slots compared off the rails -/

section SlotOff

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} (lo : Letter → Fin R.letters)
  (rail : Letter → Bool)

/-- **Two slots are the same off the rails**: one explicit letter; or letters of one datum letter, with one label and
one value when off the rails. -/
def SlotOff : SlotItem R G → SlotItem R G → Prop
  | .inl s, .inl s' => s = s'
  | .inr x, .inr y => lo x.1 = lo y.1 ∧ (rail x.1 = false → x.2 = y.2)
  | _, _ => False

/-- Every slot item is off-rail related to itself. -/
theorem slotOff_refl : ∀ a : SlotItem R G, SlotOff lo rail a a
  | .inl _ => rfl
  | .inr _ => ⟨rfl, fun _ => rfl⟩

/-- Every list of slot items is off-rail related to itself. -/
theorem forall₂_slotOff_refl : ∀ A : List (SlotItem R G), List.Forall₂ (SlotOff lo rail) A A
  | [] => List.Forall₂.nil
  | a :: A => List.Forall₂.cons (slotOff_refl lo rail a) (forall₂_slotOff_refl A)

/-- **Slots of the same letters, all on the rails, are the same off the rails.** -/
theorem forall₂_slotOff_rails : ∀ (A B : List (SlotItem R G)), A.map slotLetter = B.map slotLetter →
    (∀ a ∈ A, ∃ x, a = .inr x ∧ rail x.1 = true) → List.Forall₂ (SlotOff lo rail) A B
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: A, b :: B, h, hA => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨x, rfl, hx⟩ := hA a List.mem_cons_self
      refine List.Forall₂.cons ?_ (forall₂_slotOff_rails A B h.2 fun a' ha' => hA a' (List.mem_cons_of_mem _ ha'))
      cases b with
      | inl _ => simp [slotLetter] at h
      | inr y =>
          simp only [slotLetter, Option.some.injEq] at h
          exact ⟨by rw [h.1], fun h' => by rw [hx] at h'; cases h'⟩

end SlotOff

/-! ## The parts of the compact values from the cut graph -/

section Parts

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The parts of joined selections that are their own parts are the selections. -/
theorem partsOf_joinSels_eq {M : Type} : ∀ l : List (DecoSel R M), l ≠ [] → (∀ x ∈ l, partsOf x = [x]) →
    partsOf (joinSels l) = l
  | [], h, _ => absurd rfl h
  | [x], _, h => by simp [joinSels, h x List.mem_cons_self]
  | x :: y :: rest, _, h => by
      simp only [joinSels, partsOf, h x List.mem_cons_self,
        partsOf_joinSels_eq (y :: rest) (List.cons_ne_nil _ _) fun z hz => h z (List.mem_cons_of_mem _ hz),
        List.singleton_append]

/-- **The parts of the compact value of a key from the cut graph are the terms of its segments.** -/
theorem partsOf_compact (c : CutReads R) (n : ℕ) {segs : List (ReadSeg R)} (hne : segs ≠ []) :
    partsOf ((joinSels (segs.map c.segSel)).shiftRefs n) = segs.map fun sg => (c.segSel sg).shiftRefs n := by
  rw [partsOf_shiftRefs, partsOf_joinSels_eq _ (by simpa using hne) fun x hx => ?_, List.map_map]
  · rfl
  · obtain ⟨sg, -, rfl⟩ := List.mem_map.mp hx
    cases sg <;> rfl

/-- **The reference of a part of the compact value of a key from the cut graph**: at the run of a segment of the
key, the node of its slice moved by the length of the program, under the address of its term. -/
theorem leafRef_compact (c : CutReads R) (n : ℕ) {segs : List (ReadSeg R)} {k st len : ℕ} {rev dual : Bool}
    {g : AccTerm} (hk : segs[k]? = some (.run st len rev dual g)) :
    leafRef ((joinSels (segs.map c.segSel)).shiftRefs n) k =
      some (runNode (c.runEntry (st, len)).1 (c.runEntry (st, len)).2.1 rev dual + n, c.termAddr g, !rev) := by
  have hne : segs ≠ [] := by
    rintro rfl
    simp at hk
  unfold leafRef
  rw [partsOf_compact c n hne, List.getElem?_map, hk]
  rfl

end Parts

/-! ## The merged value of a key piece by piece -/

section Pieces

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters) (rail : Letter → Bool)
  {G : Type} [Group G] (leaf : ℕ → G) (v : CEnd → CutValG G) (vals : List (CutValG G)) (P₀ Q : DecoProgram)
  (pv : ℕ → G) (τ : DecoSel R ℕ)

omit [Group G] in
/-- Slots carrying the letters of a stretch off the rails are off the rails. -/
theorem offRail_of_letters : ∀ (A : List (SlotItem R G)) (W : DecoWord), A.map slotLetter = W.map (fun u => some u.1) →
    (∀ u ∈ W, rail u.1 = false) → ∀ a ∈ A, offRail rail a = true
  | [], _, _, _ => fun _ h => absurd h List.not_mem_nil
  | _ :: _, [], h, _ => by simp at h
  | a :: A, u :: W, h, hW => by
      simp only [List.map_cons, List.cons.injEq] at h
      intro a' ha'
      rcases List.mem_cons.mp ha' with rfl | ha'
      · cases a' with
        | inl _ => simp [slotLetter] at h
        | inr x =>
            simp only [slotLetter, Option.some.injEq] at h
            show (!rail x.1) = true
            rw [h.1, hW u List.mem_cons_self]
            rfl
      · exact offRail_of_letters A W h.2 (fun u' hu' => hW u' (List.mem_cons_of_mem _ hu')) a' ha'

omit [Group G] in
/-- Taking as many entries as a prefix has is the prefix. -/
theorem take_length_take {α : Type} (l : List α) (m : ℕ) : l.take (l.take m).length = l.take m := by
  rw [List.take_eq_take_iff, List.length_take]
  omega

/-- A stretch of the slots of a decorated word is the stretch of the word mapped to slots. -/
theorem stretch_map_slots (w : ℕ) (b : Bool) (s e : ℕ) :
    (((decoWordAt Q w b).map fun u => (.inr (u.1, u.2.1, 1 * (u.2.2.map pv).prod) : SlotItem R G)).drop s).take
      (e - s) = (((decoWordAt Q w b).drop s).take (e - s)).map
        fun u => (.inr (u.1, u.2.1, 1 * (u.2.2.map pv).prod) : SlotItem R G) := by
  rw [List.map_take, List.map_drop]

/-- **The merged value of pure stretches cut alike with their items and segments has the slots of the items off the
rails and their letters on the rails**, piece by piece (Lemmas 14.22, 14.36 and 14.37), the parts numbered from `i₀`. -/
theorem forall₂_slotOff_pieces (ψ : ℕ → ℕ) (hdual : ∀ a, rail (dualLetter a) = rail a) (hvoff : ∀ x ∈ vals, rail x.1 =
    false) :
    ∀ (ts : List (List (ReadItem R) × RawPiece R × List (ReadSeg R))) (i₀ : ℕ),
      (∀ t ∈ ts, PieceTriple rail leaf v vals P₀ t ∧ ∃ q, t.2.1 = .inr q) →
      (∀ t ∈ ts, ∀ w b s e f, t.2.1 = .inr (w, b, s, e, f) →
        ((decoWordAt Q (ψ w) b).drop s).take (e - s) = ((decoWordAt P₀ w b).drop s).take (e - s)) →
      (∀ q ∈ (numberPieces i₀ (ts.map fun t => t.2.1)).map (movePiece ψ), PiecePure Q rail q) →
      (∀ k sg, (ts.flatMap fun t => t.2.2)[k]? = some sg →
        ∃ j m b', leafRef τ (i₀ + k) = some (j, m, b') ∧
          DecoSel.slots Q pv (.ref j (pv m) b' : DecoSel R G) = segSlots leaf vals sg) →
      List.Forall₂ (SlotOff lo rail)
        (((numberPieces i₀ (ts.map fun t => t.2.1)).map (movePiece ψ)).flatMap fun q =>
          DecoSel.slots Q pv (pieceTerm Q pv rail τ q))
        (ts.flatMap fun t => t.1.flatMap (readSlot leaf v)) := by
  intro ts
  induction ts with
  | nil => intro _ _ _ _ _; exact List.Forall₂.nil
  | cons t ts ih =>
      intro i₀ hT hfit hpure href
      obtain ⟨I, π, S⟩ := t
      obtain ⟨hπ, q, hq⟩ := hT _ List.mem_cons_self
      simp only at hq
      subst hq
      obtain ⟨w, b, s, e, f⟩ := q
      obtain ⟨hlet, hflag, hrun, hnil, hfilt⟩ := hπ
      dsimp only at hlet hflag hrun hnil hfilt
      have hfitQ := hfit _ List.mem_cons_self w b s e f rfl
      have hT' : ∀ t ∈ ts, PieceTriple rail leaf v vals P₀ t ∧ ∃ q, t.2.1 = .inr q := fun t ht =>
        hT t (List.mem_cons_of_mem _ ht)
      have hfit' := fun t ht => hfit t (List.mem_cons_of_mem _ ht)
      have hlenI : (I.flatMap (readSlot leaf v)).length = (((decoWordAt Q (ψ w) b).drop s).take (e - s)).length := by
        have h := congrArg List.length hlet
        rw [List.length_map, stretchLetters, List.length_map] at h
        rw [h, hfitQ]
      have hletQ : (I.flatMap (readSlot leaf v)).map slotLetter =
          (((decoWordAt Q (ψ w) b).drop s).take (e - s)).map fun u => some u.1 := by
        rw [hlet, stretchLetters, hfitQ]
      have key : ∀ (i₁ : ℕ) (p : Option ℕ), (f = true → p = some i₀) →
          (f = true → ∃ sg, S = [sg] ∧ ∃ j m b', leafRef τ i₀ = some (j, m, b') ∧
            DecoSel.slots Q pv (.ref j (pv m) b' : DecoSel R G) = segSlots leaf vals sg) →
          (∀ q ∈ (numberPieces i₁ (ts.map fun t => t.2.1)).map (movePiece ψ), PiecePure Q rail q) →
          PiecePure (R₀ := R) Q rail (.inr (ψ w, b, s, e, p)) →
          (∀ k sg, (ts.flatMap fun t => t.2.2)[k]? = some sg →
            ∃ j m b', leafRef τ (i₁ + k) = some (j, m, b') ∧
              DecoSel.slots Q pv (.ref j (pv m) b' : DecoSel R G) = segSlots leaf vals sg) →
          List.Forall₂ (SlotOff lo rail)
            ((.inr (ψ w, b, s, e, p) :: (numberPieces i₁ (ts.map fun t => t.2.1)).map (movePiece ψ)).flatMap fun q =>
              DecoSel.slots Q pv (pieceTerm Q pv rail τ q))
            (((I, (.inr (w, b, s, e, f) : RawPiece R), S) :: ts).flatMap fun t => t.1.flatMap (readSlot leaf v)) := by
        intro i₁ p hp hhead hpure' hpq href'
        rw [List.flatMap_cons, List.flatMap_cons]
        refine List.rel_append ?_ (ih i₁ hT' hfit' hpure' href')
        obtain ⟨fl, hfl⟩ := hpq
        rw [pieceTerm_of_pure Q pv rail τ hfl]
        split_ifs with hemp
        · have h0 : I.flatMap (readSlot leaf v) = [] := by
            rw [← List.length_eq_zero_iff, hlenI, hemp]
            rfl
          rw [h0]
          exact List.Forall₂.nil
        cases fl with
        | true =>
            simp only [catTerms, DecoSel.slots, List.map_nil, List.append_nil, blockTerm]
            rw [slots_refSliceM, Nat.add_sub_cancel_left]
            have hsl : ((DecoSel.slots Q pv (.ref (ψ w) 1 b : DecoSel R G)).drop s).take
                (((decoWordAt Q (ψ w) b).drop s).take (e - s)).length =
                (((decoWordAt Q (ψ w) b).drop s).take (e - s)).map
                  fun u => (.inr (u.1, u.2.1, 1 * (u.2.2.map pv).prod) : SlotItem R G) := by
              rw [← stretch_map_slots]
              show (((decoWordAt Q (ψ w) b).map fun u => (.inr (u.1, u.2.1, 1 * (u.2.2.map pv).prod) : SlotItem R
                G)).drop
                s).take (((decoWordAt Q (ψ w) b).drop s).take (e - s)).length = _
              rw [← List.map_drop, ← List.map_take, take_length_take, List.map_take]
            rw [hsl]
            refine forall₂_slotOff_rails lo rail _ _ ?_ fun a ha => ?_
            · rw [hletQ, List.map_map]
              rfl
            · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
              exact ⟨_, rfl, hfl u hu⟩
        | false =>
            have hany : ((((decoWordAt P₀ w b).drop s).take (e - s)).any fun u => !rail u.1) = true := by
              rw [← hfitQ]
              obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hemp
              exact List.any_eq_true.mpr ⟨u, hu, by rw [hfl u hu]; rfl⟩
            have hf := hflag hany
            obtain ⟨sg, hS, j, m, b', hleaf, hsl⟩ := hhead hf
            rw [hp hf]
            simp only [catTerms, DecoSel.slots, List.map_nil, List.append_nil, blockTerm, Option.bind_some, hleaf]
            rw [slots_refSliceM, Nat.zero_add, Nat.sub_zero, List.drop_zero, hsl]
            have hIoff : (I.flatMap (readSlot leaf v)).filter (offRail rail) = I.flatMap (readSlot leaf v) :=
              List.filter_eq_self.mpr (offRail_of_letters rail _ _ hletQ hfl)
            have hSoff : (segSlots leaf vals sg).filter (offRail rail) = segSlots leaf vals sg :=
              List.filter_eq_self.mpr (offRail_segSlots hdual leaf hvoff sg)
            rw [hS, List.flatMap_singleton, hSoff, hIoff] at hfilt
            rw [← hfilt, ← hlenI, List.take_length]
            exact forall₂_slotOff_refl lo rail _
      cases f with
      | true =>
          obtain ⟨st, len, rev, d, g, hS⟩ := hrun rfl
          refine key (i₀ + 1) (some i₀) (fun _ => rfl) (fun _ => ⟨_, hS, ?_⟩)
            (fun q hq => hpure q (List.mem_cons_of_mem _ hq)) (hpure _ List.mem_cons_self) fun k sg hk => ?_
          · have h := href 0 (.run st len rev d g) (by simp [hS])
            simpa using h
          · have h := href (k + 1) sg (by simpa [hS] using hk)
            rwa [show i₀ + (k + 1) = i₀ + 1 + k by omega] at h
      | false =>
          have hS := hnil rfl
          refine key i₀ none (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
            (fun q hq => hpure q (List.mem_cons_of_mem _ hq)) (hpure _ List.mem_cons_self) fun k sg hk => ?_
          exact href k sg (by simpa [hS] using hk)

/-- Moving pieces by the identity leaves them unchanged. -/
theorem map_movePiece_id : ∀ l : List (KeyPiece R), l.map (movePiece id) = l
  | [] => rfl
  | q :: l => by
      rw [List.map_cons, map_movePiece_id l]
      cases q <;> rfl

/-- **The merged value of pure stretches cut alike with their items and segments has the slots of the items off the
rails and their letters on the rails**, as `forall₂_slotOff_pieces`, the pieces in place. -/
theorem forall₂_slotOff_pieces_id (hdual : ∀ a, rail (dualLetter a) = rail a) (hvoff : ∀ x ∈ vals, rail x.1 = false)
    (ts : List (List (ReadItem R) × RawPiece R × List (ReadSeg R))) (i₀ : ℕ)
    (hT : ∀ t ∈ ts, PieceTriple rail leaf v vals P₀ t ∧ ∃ q, t.2.1 = .inr q)
    (hfit : ∀ t ∈ ts, ∀ w b s e f, t.2.1 = .inr (w, b, s, e, f) →
      ((decoWordAt Q w b).drop s).take (e - s) = ((decoWordAt P₀ w b).drop s).take (e - s))
    (hpure : ∀ q ∈ numberPieces i₀ (ts.map fun t => t.2.1), PiecePure Q rail q)
    (href : ∀ k sg, (ts.flatMap fun t => t.2.2)[k]? = some sg →
      ∃ j m b', leafRef τ (i₀ + k) = some (j, m, b') ∧
        DecoSel.slots Q pv (.ref j (pv m) b' : DecoSel R G) = segSlots leaf vals sg) :
    List.Forall₂ (SlotOff lo rail)
      ((numberPieces i₀ (ts.map fun t => t.2.1)).flatMap fun q => DecoSel.slots Q pv (pieceTerm Q pv rail τ q))
      (ts.flatMap fun t => t.1.flatMap (readSlot leaf v)) := by
  have h := forall₂_slotOff_pieces lo rail leaf v vals P₀ Q pv τ id hdual hvoff ts i₀ hT hfit
    (by rw [map_movePiece_id]; exact hpure) href
  rwa [map_movePiece_id] at h

end Pieces

/-! ## The pieces of the ports carry no rail -/

section Ports

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- Numbering pieces that are all raw gives no left piece. -/
theorem not_inl_mem_numberPieces (z : SelWord R) : ∀ (i : ℕ) (l : List (RawPiece R)), (∀ x ∈ l, ∃ q, x = .inr q) →
    (.inl z : KeyPiece R) ∉ numberPieces i l
  | _, [], _ => List.not_mem_nil
  | i, x :: l, h => by
      obtain ⟨⟨w, b, s, e, f⟩, rfl⟩ := h x List.mem_cons_self
      have ih := fun j => not_inl_mem_numberPieces z j l fun y hy => h y (List.mem_cons_of_mem _ hy)
      cases f <;> simp [numberPieces, ih]

/-- A port piece sits at a port of a vertex and reads the address of its ribbon. -/
theorem portPieces_mem {Dd : ReplayDeco} {rail : Letter → Bool} {p : MacroState} {q : ℕ × Bool}
    {x : RawPiece R} (hx : x ∈ portPieces Dd rail p q) :
    (∃ vk, portVertex p q = some vk) ∧ ∃ s e, x = .inr (Dd.addrOf p q.1, !q.2, s, e, true) := by
  unfold portPieces at hx
  cases hq : portVertex p q with
  | none => rw [hq] at hx; exact absurd hx List.not_mem_nil
  | some vk =>
      rw [hq] at hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact ⟨⟨vk, rfl⟩, _, _, rfl⟩

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

include T hpos in
/-- **The words of the ports are off the rails** in both orientations, when the letters of the program at the ends
off the rails are off the rails. -/
theorem portWord_off
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    {q : ℕ × Bool} {vk : ℕ × ℕ} (hq : portVertex p q = some vk) (b : Bool) :
    ∀ u ∈ decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).addrOf p q.1) b,
      rail u.1 = false := by
  have hF := portFacts_terminal hB.segs hB.opp hB.ports hB.once
  have hW := portWord_endLetters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    hB hq
  obtain ⟨u0, k⟩ := vk
  obtain ⟨hu, hk, hqe⟩ := portVertex_spec hq
  have hoffq : ∀ t ∈ decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
      ((termDeco NT listOne tsrc rail p).addrOf p q.1) (!q.2), rail t.1 = false := by
    intro t ht
    have hm := List.mem_map_of_mem (f := Prod.fst) ht
    rw [hW] at hm
    obtain ⟨j, hj, hjt⟩ := List.mem_map.mp hm
    have hj' : j < portLen p (portOf p u0 k) := by rw [hqe]; exact List.mem_range.mp hj
    have he := exposedEnd_mem hF hRl hu hk hj' (hpr u0 hu k hk j hj')
    have h0 := hoff _ he
    rw [← hjt]
    split
    · exact h0
    · rw [hRl.dual]; exact h0
  cases hb : (b == q.2) with
  | false =>
      have hb' : b = !q.2 := by cases b <;> cases hq2 : q.2 <;> simp_all
      rw [hb']
      exact hoffq
  | true =>
      have hb' : b = !(!q.2) := by rw [Bool.not_not]; exact beq_iff_eq.mp hb
      rw [hb', decoWordAt_not]
      intro u hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      show rail (dualLetter t.1) = false
      rw [hRl.dual]
      exact hoffq t (List.mem_reverse.mp ht)

include T hpos in
/-- **The pieces at the cup and the cap of a rotation and at the cap of a ribbon carry no rail**, over the program
with any standalone nodes after it. -/
theorem portOrigin_railFree
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hoff : ∀ e ∈ endsOf rail p, rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = false)
    (S : SharedPositions R) {o : KeyOrigin} (ho : ∀ vi k, o ≠ .word vi k) :
    ∀ x ∈ originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o,
      pieceHasRail (compactProg S ((termDeco NT listOne tsrc rail p).prog p)) rail x = false := by
  have hfits := originPieces_fits X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    hB hRl hpr o
  have hport : ∀ x ∈ originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o,
      ∃ q vk, portVertex p q = some vk ∧ ∃ b s e i, x = .inr ((termDeco NT listOne tsrc rail p).addrOf p q.1, b, s, e,
        i) := by
    intro x hx
    have hall : ∀ l : List (RawPiece R), (∀ y ∈ l, ∃ q vk, portVertex p q = some vk ∧ ∃ b s e f,
        y = .inr ((termDeco NT listOne tsrc rail p).addrOf p q.1, b, s, e, f)) →
        x ∈ numberPieces 0 l → ∃ q vk, portVertex p q = some vk ∧ ∃ b s e i,
          x = .inr ((termDeco NT listOne tsrc rail p).addrOf p q.1, b, s, e, i) := by
      intro l hl hxl
      rcases x with z | ⟨w, b, s, e, i⟩
      · exact absurd hxl (not_inl_mem_numberPieces z 0 l fun y hy => by
          obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hl y hy
          exact ⟨_, rfl⟩)
      · obtain ⟨f, hf⟩ := mem_numberPieces_inr 0 l hxl
        obtain ⟨q, vk, hq, b', s', e', f', he⟩ := hl _ hf
        simp only [Sum.inr.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := he
        exact ⟨q, vk, hq, _, _, _, _, rfl⟩
    have hp1 : ∀ q, ∀ y ∈ portPieces (R := R) (termDeco NT listOne tsrc rail p) rail p q, ∃ q' vk, portVertex p q' =
        some vk ∧
        ∃ b s e f, y = .inr ((termDeco NT listOne tsrc rail p).addrOf p q'.1, b, s, e, f) := by
      intro q y hy
      obtain ⟨⟨vk, hvk⟩, s, e, rfl⟩ := portPieces_mem hy
      exact ⟨q, vk, hvk, _, _, _, _, rfl⟩
    have hp2 : ∀ q, ∀ y ∈ ((portPieces (R := R) (termDeco NT listOne tsrc rail p) rail p q).map
        (mirrorPiece (portLen p q))).reverse, ∃ q' vk, portVertex p q' = some vk ∧
        ∃ b s e f, y = .inr ((termDeco NT listOne tsrc rail p).addrOf p q'.1, b, s, e, f) := by
      intro q y hy
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
      obtain ⟨⟨vk, hvk⟩, s, e, rfl⟩ := portPieces_mem hy'
      exact ⟨q, vk, hvk, _, _, _, _, rfl⟩
    cases o with
    | word vi k => exact absurd rfl (ho vi k)
    | rotCup q P =>
        exact hall _ (fun y hy => (List.mem_append.mp hy).elim (hp2 q y) (hp1 q y)) hx
    | rotCap q P =>
        exact hall _ (fun y hy => (List.mem_append.mp hy).elim (hp2 q y) (hp1 q y)) hx
    | ribCap q₀ P₀ q₁ P₁ =>
        exact hall _ (fun y hy => (List.mem_append.mp hy).elim (hp1 q₀ y) (hp1 q₁ y)) hx
  intro x hx
  obtain ⟨q, vk, hq, b, s, e, i, rfl⟩ := hport x hx
  have hfit : e ≤ (decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
      ((termDeco NT listOne tsrc rail p).addrOf p q.1) b).length := hfits _ hx
  show railIn _ rail _ b s e = false
  unfold railIn
  rw [decoWordAt_compactProg_of_fits S _ hfit, List.any_eq_false]
  intro u hu
  rw [portWord_off X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hRl hpr hoff
    hq b u (List.mem_of_mem_drop (List.mem_of_mem_take hu))]
  decide

end Ports

end CutGraph

end SymPlGH.Record.Direct
