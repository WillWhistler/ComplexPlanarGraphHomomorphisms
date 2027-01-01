module

public import SymPlGH.Even.Direct.Cut.CutMergedSlots

/-!
# The slots of the merged values over a program to which the pieces are moved

Lemmas 14.22, 14.36 and 14.37. The merged values read their stretches only through the words of the
nodes of the stretches and the compact values only through the standalone nodes. So when the pieces are moved to
nodes of another program with the same words, followed by the same standalone nodes, the merged values have the same
slots (`slots_mergeKey_moved`): the blocks of a stretch and the stretch itself are unchanged
(`decoWordAt_moved`, `railBlocks_moved`), a block on the rails reads the same letters under the unit, and a block off
the rails reads the same standalone node (`slots_blockTerm_moved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Moved

variable {L : ExactFieldPresentation} {R : RecordDatum L} (S : SharedPositions R) (P₀ Pc : DecoProgram) (ψ : ℕ → ℕ)

/-- **Pieces moved to a program with the same words**: every stretch moved to a node of the program with its word,
and fitting in the word of its node. -/
def MovedFits (pieces : List (KeyPiece R)) : Prop :=
  ∀ w b s e x, (.inr (w, b, s, e, x) : KeyPiece R) ∈ pieces →
    ψ w < Pc.length ∧ Pc.word (ψ w) = P₀.word w ∧ e ≤ (decoWordAt P₀ w b).length

/-- The decorated word at a moved address is the decorated word at the original address. -/
theorem decoWordAt_moved {w : ℕ} (hlt : ψ w < Pc.length) (hw : Pc.word (ψ w) = P₀.word w) (hwl : w < P₀.length)
    (b : Bool) : decoWordAt (compactProg S Pc) (ψ w) b = decoWordAt (compactProg S P₀) w b := by
  unfold decoWordAt compactProg
  rw [DecoProgram.word_append _ _ hlt, DecoProgram.word_append _ _ hwl, hw]

/-- A nonempty stretch of a decorated word lies at an address of the program. -/
theorem lt_length_of_stretch_ne_nil {w : ℕ} {b : Bool} {s e : ℕ} (he : e ≤ (decoWordAt P₀ w b).length)
    (hne : s < e) : w < P₀.length := by
  by_contra hw
  have h0 : decoWordAt P₀ w b = [] := by
    simp [decoWordAt, DecoProgram.word_of_length_le P₀ (Nat.le_of_not_lt hw)]
  rw [h0, List.length_nil] at he
  omega

/-- **A moved stretch reads the same letters.** -/
theorem stretch_moved {w : ℕ} {b : Bool} {s e : ℕ} (hlt : ψ w < Pc.length) (hw : Pc.word (ψ w) = P₀.word w)
    (he : e ≤ (decoWordAt P₀ w b).length) :
    ((decoWordAt (compactProg S Pc) (ψ w) b).drop s).take (e - s) =
      ((decoWordAt (compactProg S P₀) w b).drop s).take (e - s) := by
  by_cases hse : e ≤ s
  · rw [show e - s = 0 by omega, List.take_zero, List.take_zero]
  · rw [decoWordAt_moved S P₀ Pc ψ hlt hw (lt_length_of_stretch_ne_nil P₀ (s := s) he (by omega))]

/-- `any` depends only on the values on the list. -/
theorem any_congr_mem {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.any f = l.any g
  | [], _ => rfl
  | x :: l, h => by
      rw [List.any_cons, List.any_cons, h x List.mem_cons_self,
        any_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- The rail blocks depend only on the stretch of the word. -/
theorem railBlocks_congr (rail : Letter → Bool) {W W' : DecoWord} {s e : ℕ}
    (h : (W.drop s).take (e - s) = (W'.drop s).take (e - s)) : railBlocks rail W s e = railBlocks rail W' s e := by
  unfold railBlocks
  rw [h]

/-- Moving pieces does not change whether they have rails. -/
theorem pieceHasRail_moved (rail : Letter → Bool) {pieces : List (KeyPiece R)} (hmv : MovedFits P₀ Pc ψ pieces) :
    ∀ q ∈ pieces, pieceHasRail (compactProg S Pc) rail (movePiece ψ q) = pieceHasRail (compactProg S P₀) rail q
  | .inl _, _ => rfl
  | .inr (w, b, s, e, x), hq => by
      obtain ⟨hlt, hw, he⟩ := hmv w b s e x hq
      show railIn _ rail (ψ w) b s e = railIn _ rail w b s e
      unfold railIn
      rw [stretch_moved S P₀ Pc ψ hlt hw he]

/-- Moving pieces does not change whether they are pure. -/
theorem piecePure_moved (rail : Letter → Bool) {pieces : List (KeyPiece R)} (hmv : MovedFits P₀ Pc ψ pieces) :
    ∀ q ∈ pieces, PiecePure (compactProg S Pc) rail (movePiece ψ q) ↔ PiecePure (compactProg S P₀) rail q
  | .inl _, _ => Iff.rfl
  | .inr (w, b, s, e, x), hq => by
      obtain ⟨hlt, hw, he⟩ := hmv w b s e x hq
      show StretchPure rail _ s e ↔ StretchPure rail _ s e
      unfold StretchPure
      rw [stretch_moved S P₀ Pc ψ hlt hw he]

variable {G : Type} [Group G] (dv : ℕ → G) (rail : Letter → Bool)

/-- The compact value of a key over a program with the standalone nodes after it, its references moved by the length
of the program. -/
def compactAt (tbl : List (ℕ × DecoSel R ℕ)) (n off : ℕ) : DecoSel R ℕ :=
  ((tbl.lookup off).map (DecoSel.shiftRefs n)).getD (.lit [])

/-- The leaf reference of the compact table, relative to its base, does not depend on the base. -/
theorem leafRef_compactAt (tbl : List (ℕ × DecoSel R ℕ)) (n n' off i : ℕ) :
    (leafRef (compactAt tbl n off) i).map (fun r => (r.1 - n, r.2)) =
      (leafRef (compactAt tbl n' off) i).map (fun r => (r.1 - n', r.2)) := by
  unfold compactAt leafRef
  cases tbl.lookup off with
  | none => cases i <;> rfl
  | some σ =>
      simp only [Option.map_some, Option.getD_some, partsOf_shiftRefs, List.getElem?_map]
      cases (partsOf σ)[i]? with
      | none => rfl
      | some τ =>
          cases τ <;> simp [DecoSel.shiftRefs]

/-- A leaf reference of the compact table lies at or above the base. -/
theorem leafRef_compactAt_ge (tbl : List (ℕ × DecoSel R ℕ)) (n off i : ℕ) {j m : ℕ} {b : Bool}
    (h : leafRef (compactAt tbl n off) i = some (j, m, b)) : n ≤ j := by
  unfold compactAt leafRef at h
  cases htl : tbl.lookup off with
  | none =>
      rw [htl] at h
      cases i <;> simp [partsOf] at h
  | some σ =>
      rw [htl] at h
      simp only [Option.map_some, Option.getD_some, partsOf_shiftRefs, List.getElem?_map] at h
      cases hp : (partsOf σ)[i]? with
      | none => rw [hp] at h; simp at h
      | some τ =>
          rw [hp] at h
          cases τ <;> simp [DecoSel.shiftRefs] at h
          omega

/-- **A block of a moved stretch has the slots it had**, over the program with the standalone nodes after it. -/
theorem slots_blockTerm_moved (tbl : List (ℕ × DecoSel R ℕ)) (off : ℕ) {w : ℕ} {b : Bool} {s e : ℕ}
    (hlt : ψ w < Pc.length) (hw : Pc.word (ψ w) = P₀.word w) (he : e ≤ (decoWordAt P₀ w b).length) (p : Option ℕ)
    (blk : Bool × ℕ × ℕ × ℕ) (hblk : blk ∈ railBlocks rail (decoWordAt (compactProg S P₀) w b) s e) :
    DecoSel.slots (compactProg S Pc) dv (blockTerm (compactProg S Pc) dv (compactAt tbl Pc.length off) (ψ w) b p blk) =
      DecoSel.slots (compactProg S P₀) dv (blockTerm (compactProg S P₀) dv (compactAt tbl P₀.length off) w b p blk) :=
        by
  have hne : (((decoWordAt (compactProg S P₀) w b).drop s).take (e - s)) ≠ [] := by
    intro h0
    unfold railBlocks at hblk
    rw [h0] at hblk
    simp [flagRuns, placeRuns] at hblk
  have hse : s < e := by
    by_contra h
    exact hne (by rw [show e - s = 0 by omega, List.take_zero])
  have hwl := lt_length_of_stretch_ne_nil P₀ he hse
  have hword := decoWordAt_moved S P₀ Pc ψ hlt hw hwl b
  have hunit : ∀ x n : ℕ, DecoSel.slots (compactProg S Pc) dv (refSliceM (R := R) (compactProg S Pc) dv (ψ w) 1 b x
      (x + n)) = DecoSel.slots (compactProg S P₀) dv (refSliceM (R := R) (compactProg S P₀) dv w 1 b x (x + n)) := by
    intro x n
    rw [slots_refSliceM, slots_refSliceM]
    simp only [DecoSel.slots, hword]
  obtain ⟨f, x, n, k⟩ := blk
  cases f with
  | true => exact hunit x n
  | false =>
      simp only [blockTerm]
      have hl := leafRef_compactAt tbl Pc.length P₀.length off
      cases hp : p with
      | none => exact hunit x n
      | some i =>
          simp only [Option.bind_some]
          have hli := hl i
          cases h1 : leafRef (compactAt tbl Pc.length off) i with
          | none =>
              rw [h1] at hli
              cases h2 : leafRef (compactAt tbl P₀.length off) i with
              | none => exact hunit x n
              | some r => rw [h2] at hli; simp at hli
          | some r =>
              rw [h1] at hli
              cases h2 : leafRef (compactAt tbl P₀.length off) i with
              | none => rw [h2] at hli; simp at hli
              | some r' =>
                  rw [h2] at hli
                  obtain ⟨j, m, b'⟩ := r
                  obtain ⟨j', m', b''⟩ := r'
                  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hli
                  obtain ⟨hj, rfl, rfl⟩ := hli
                  have hge := leafRef_compactAt_ge tbl Pc.length off i h1
                  have hge' := leafRef_compactAt_ge tbl P₀.length off i h2
                  simp only
                  rw [slots_refSliceM, slots_refSliceM]
                  simp only [DecoSel.slots]
                  rw [show j = (j - Pc.length) + Pc.length by omega, show j' = (j' - P₀.length) + P₀.length by omega,
                    hj, compactProg, compactProg, decoWordAt_append_shiftRefs, decoWordAt_append_shiftRefs]

/-- **A moved piece has the slots it had** in its merged term. -/
theorem slots_pieceTerm_moved (tbl : List (ℕ × DecoSel R ℕ)) (off : ℕ) {pieces : List (KeyPiece R)}
    (hmv : MovedFits P₀ Pc ψ pieces) :
    ∀ q ∈ pieces, DecoSel.slots (compactProg S Pc) dv
        (pieceTerm (compactProg S Pc) dv rail (compactAt tbl Pc.length off) (movePiece ψ q)) =
      DecoSel.slots (compactProg S P₀) dv (pieceTerm (compactProg S P₀) dv rail (compactAt tbl P₀.length off) q)
  | .inl _, _ => rfl
  | .inr (w, b, s, e, x), hq => by
      obtain ⟨hlt, hw, he⟩ := hmv w b s e x hq
      show DecoSel.slots _ dv (catTerms ((railBlocks rail (decoWordAt (compactProg S Pc) (ψ w) b) s e).map
        (blockTerm (compactProg S Pc) dv (compactAt tbl Pc.length off) (ψ w) b x))) = DecoSel.slots _ dv
          (catTerms ((railBlocks rail (decoWordAt (compactProg S P₀) w b) s e).map
            (blockTerm (compactProg S P₀) dv (compactAt tbl P₀.length off) w b x)))
      rw [railBlocks_congr rail (stretch_moved S P₀ Pc ψ hlt hw he), slots_catTerms, slots_catTerms,
        List.flatMap_map, List.flatMap_map]
      exact List.flatMap_congr fun blk hblk =>
        slots_blockTerm_moved S P₀ Pc ψ dv rail tbl off hlt hw he x blk hblk

/-- **The compact value has the same slots over every program with the standalone nodes after it.** -/
theorem slots_compactAt (tbl : List (ℕ × DecoSel R ℕ)) (off : ℕ) :
    DecoSel.slots (compactProg S Pc) dv ((compactAt tbl Pc.length off).map dv) =
      DecoSel.slots (compactProg S P₀) dv ((compactAt tbl P₀.length off).map dv) := by
  unfold compactAt
  cases tbl.lookup off with
  | none => rfl
  | some σ =>
      simp only [Option.map_some, Option.getD_some, DecoSel.map_shiftRefs, compactProg, slots_append_shiftRefs]

/-- **A merged value of moved pieces has the slots it had**, over the program with the standalone nodes after it. -/
theorem slots_mergeKey_moved (tbl : List (ℕ × DecoSel R ℕ)) (off : ℕ) {pieces : List (KeyPiece R)}
    (hmv : MovedFits P₀ Pc ψ pieces) :
    DecoSel.slots (compactProg S Pc) dv
        (mergeKey (compactProg S Pc) dv rail (compactAt tbl Pc.length off) (pieces.map (movePiece ψ))) =
      DecoSel.slots (compactProg S P₀) dv (mergeKey (compactProg S P₀) dv rail (compactAt tbl P₀.length off) pieces) :=
        by
  have hany : (pieces.map (movePiece ψ)).any (pieceHasRail (compactProg S Pc) rail) =
      pieces.any (pieceHasRail (compactProg S P₀) rail) := by
    rw [List.any_map]
    exact any_congr_mem fun q hq => pieceHasRail_moved S P₀ Pc ψ rail hmv q hq
  unfold mergeKey
  rw [hany]
  split
  · rw [slots_catTerms, slots_catTerms, List.map_map, List.flatMap_map, List.flatMap_map]
    exact List.flatMap_congr fun q hq => slots_pieceTerm_moved S P₀ Pc ψ dv rail tbl off hmv q hq
  · exact slots_compactAt S P₀ Pc dv tbl off

end Moved

end CutGraph

end SymPlGH.Record.Direct
