module

public import SymPlGH.Even.Direct.NodeTurnsData

/-!
# The coupon nodes and the owners of a terminal state in order

See Section 14. A coupon node of a terminal state is an
occurrence on its port word, read at its output: its runs have the unit as member, or their frame when they enter,
and its output reader layer reads the decorated words of its ports under these members (`stateOK_coupon`). An owner
is read through its recipe typed by segments from the empty word to its ports: its members are threaded through the
recipe by `memOut`, its oracle values are those of its word nodes and its carried positions those of the reader
layers of its occurrences; when its entering runs evaluate to their frames, it is in order (`stateOK_owner`).

Through a reading of the members (Lemmas 13.25 and 14.37) the same holds with every port read
from its lift and every word of a recipe from the lift of its word, the oracle read by the readers of the word nodes,
at the admissible values of the leaves and frames, when the carried positions read at the lifts `cl` gives them the
slots of the lifts of their letters (`stateOK_couponR`, `stateOK_ownerFR`, `stateOK_ownerR`); the reader layer of a row
reads every port from its lift (`MemberReading.rowCarriedL`), and the first arm of a tensor product reads its input
moved by the second arm when the occurrence leaves are labels (`tensorMovesR_of_iota`). The one-datum statements are
their instances at the decorated reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Selected words of rows of segment lists -/

section Rows

variable (P : DecoProgram) (D : DecoReading R)

/-- The denotation of a segment selection over a flat map is the concatenation of the denotations. -/
theorem den_segSel_flatMap (f : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (ev : AccTerm → R.Perms) :
    ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)), List.Forall₂ (fun q ms => (f q).length = ms.length) row mss →
      DecoSel.den P D ((segSel (row.flatMap f) mss.flatten).map ev) =
        (List.zipWith (fun q ms => DecoSel.den P D ((segSel (f q) ms).map ev)) row mss).flatten
  | [], [], .nil => rfl
  | q :: row, ms :: mss, .cons h t => by
      rw [List.flatMap_cons, List.flatten_cons, den_segSel_append P D _ _ _ _ _ h, den_segSel_flatMap f ev row mss t]
      rfl

/-- There is one letter reference per letter of the segment word. -/
theorem length_letterRefs_segDecoWord : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm), l.length = ms.length →
    (letterRefs P l ms).length = (segDecoWord P l).length
  | [], [], _ => rfl
  | s :: l, m :: ms, h => by
      have := length_letterRefs_segDecoWord l ms (by simpa using h)
      simp only [letterRefs, segDecoWord, List.zipWith_cons_cons, List.flatten_cons, List.map_cons,
        List.length_append, List.length_map, List.length_range] at this ⊢
      rw [this, length_decoWordAt]

/-- Every carried entry has its variable between the base and the base plus the count. -/
theorem carriedAt_vars (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) :
    ∀ e ∈ carriedAt P base l ms, base ≤ e.2.2 ∧ e.2.2 < base + (letterRefs P l ms).length := by
  intro e he
  rw [carriedAt, List.mem_mapIdx] at he
  obtain ⟨j, hj, rfl⟩ := he
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

end Rows

/-! ## The variables of the reads -/

/-- The variable kinds after adding reads extend those of the expression. -/
theorem varKinds_withReads {n : ℕ} {S : CouponSignature n} (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ)
    (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S),
      ∃ tail, CExpr.varKinds (withReads letter endOf e0 addr row pieces c) = CExpr.varKinds c ++ tail
  | [], _ => ⟨[], by simp [withReads]⟩
  | st :: rest, c => by
      obtain ⟨tail, ht⟩ := varKinds_withReads letter endOf e0 addr row rest
        (if readPort endOf st ∈ row then
          .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c)
      have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp only [withReads, List.foldl_cons]
      rw [hW, ht]
      split_ifs
      · exact ⟨CExpr.varKinds (readLayer (S := S) e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) ++
          tail,
          by simp [CExpr.varKinds]⟩
      · exact ⟨tail, rfl⟩

/-! ## The keys and variables of a recipe -/

section RecipeCount

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)

/-- The turns of a pass have distinct offsets. -/
theorem passTurns_nodup : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    ((passTurns NT ws ra cutsAt segs cw cv tabV rail r offW offV ms).map Prod.fst).Nodup
  | .coupon l s t, offW, offV, ms => by
      simp only [passTurns]
      split_ifs
      · cases tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t))) <;> simp
      · simp
  | .identity _, _, _, _ => by simp [passTurns]
  | .cup _, _, _, _ => by simp [passTurns]
  | .cap _, _, _, _ => by
      simp only [passTurns]
      split <;> simp
  | .comp f g, offW, offV, ms => by
      simp only [passTurns, List.map_append]
      refine List.nodup_append.mpr ⟨passTurns_nodup f _ _ _, passTurns_nodup g _ _ _, fun a ha b hb hab => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
      have h1 := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail f offW offV ms e he
      have h2 := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail g _ _ _ e' he'
      omega
  | .tensor f g, offW, offV, ms => by
      simp only [passTurns, List.map_append]
      refine List.nodup_append.mpr ⟨passTurns_nodup f _ _ _, passTurns_nodup g _ _ _, fun a ha b hb hab => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
      have h1 := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail f offW offV _ e he
      have h2 := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail g _ _ _ e' he'
      omega

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws in
/-- Every carried entry of a pass has its variable in range. -/
theorem passCarried_vars : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    WordsOK NT ws ra cutsAt segs P X carries r →
      AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms →
    ms.length = (r.segSrc segs ra).length →
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r offW offV ms,
      offV ≤ e.2.2 ∧ e.2.2 < offV + nVars (recipeC NT ws ra cutsAt r)
  | .coupon l s t, offW, offV, ms, hW, hA, hl, e, he => by
      obtain ⟨hs, ht, hocc, hfa⟩ := hW
      simp only [Expr.segSrc] at hl
      cases hL : NT.listOne l
      · obtain ⟨k, hk, hin, hout, -, hdec⟩ := hocc hL
        simp only [AtomsOK, hL, Bool.false_eq_true, ite_false] at hA
        have hli : (letterRefs P (segs (ra s)) ms).length = (R.signature.input k).length := by
          rw [length_letterRefs_segDecoWord P _ ms hl.symm, length_labelled ws P hws (ra s) _ hs, hin, List.length_map]
        have hlo : (letterRefs P (segs (ra t)) (cv offV)).length = (R.signature.output k).length := by
          rw [length_letterRefs_segDecoWord P _ _ hA.symm, length_labelled ws P hws (ra t) _ ht, hout, List.length_map]
        cases hd : decoderLeg NT ws l (ra t) k with
        | none =>
            have hc : recipeC NT ws ra cutsAt (.coupon l s t) = occExpr k := by
              simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
            simp only [passCarried, hL, hk, hd, Bool.false_eq_true, ite_false, List.mem_append] at he
            rw [hc]
            have nv : nVars (occExpr (S := R.signature) k) =
                (R.signature.input k).length + (1 + (R.signature.output k).length) := by
              simp [occExpr, nVars, CExpr.varKinds]
              omega
            rw [nv]
            rcases he with he | he
            · have := carriedAt_vars P _ _ _ e he
              omega
            · have := carriedAt_vars P _ _ _ e he
              omega
        | some r =>
            have hc : recipeC NT ws ra cutsAt (.coupon l s t) = decoderExpr k r := by
              simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
            obtain ⟨sz, sl, hsegs, hsl⟩ := hdec r hd
            simp only [passCarried, hL, hk, hd, Bool.false_eq_true, ite_false, List.mem_append] at he
            rw [hc]
            have nv : nVars (decoderExpr (S := R.signature) k r) =
                (R.signature.input k).length + (1 + (R.signature.output k).dropLast.length) := by
              simp [decoderExpr, nVars, CExpr.varKinds]
              omega
            rw [nv]
            -- the reader layer of the output reads the target segments but the leg, of one letter
            have hcvl : (cv offV).length = sz.length + 1 := by rw [hA, hsegs]; simp
            have hsplit : letterRefs P (sz ++ [sl]) (cv offV) =
                letterRefs P sz ((cv offV).take sz.length) ++ letterRefs P [sl] ((cv offV).drop sz.length) := by
              conv_lhs => rw [← List.take_append_drop sz.length (cv offV)]
              rw [letterRefs, List.zipWith_append (by rw [List.length_take]; omega), List.flatten_append]
              rfl
            have h1 : (letterRefs P [sl] ((cv offV).drop sz.length)).length = 1 := by
              rw [length_letterRefs_segDecoWord P _ _ (by rw [List.length_drop, List.length_singleton]; omega), hsl]
            have h2 : letterRefs P sz (cv offV) = letterRefs P sz ((cv offV).take sz.length) := by
              rw [letterRefs, letterRefs, ← zipWith_take_length]
            have hl3 := congrArg List.length hsplit
            rw [List.length_append, h1, ← h2, ← hsegs, hlo] at hl3
            rw [hsegs, List.dropLast_concat] at he
            have hod : (R.signature.output k).dropLast.length = (R.signature.output k).length - 1 :=
              List.length_dropLast
            rcases he with he | he
            · have := carriedAt_vars P _ _ _ e he
              omega
            · have := carriedAt_vars P _ _ _ e he
              omega
      · simp only [AtomsOK, hL, ite_true] at hA
        simp only [passCarried, hL, ite_true, List.mem_append] at he
        have hc : recipeC NT ws ra cutsAt (.coupon l s t) = couponExpr NT ws l (ra s) (ra t) := rfl
        rw [hc, nVars_couponExpr_listOne hL (hfa hL) (offV + inVars NT ws l (ra s) (ra t))
          (cw (offW + inWords NT ws l (ra s) (ra t))) hA.1]
        have hiv := inVars_eq_length (hfa hL) offV ms hl
        rcases he with he | he
        · -- a reader of a read input
          have := inCarried_var e he
          omega
        · -- a reader of a fresh output
          have := freshCarried_var P (offV + inVars NT ws l (ra s) (ra t)) (segs (ra t))
            (cw (offW + inWords NT ws l (ra s) (ra t))) (segFresh NT segs l (ra s) (ra t)) e he
          omega
  | .identity _, _, _, _, _, _, _, e, he => by simp [passCarried] at he
  | .cup _, _, _, _, _, _, _, e, he => by simp [passCarried] at he
  | .cap w, _, offV, _, _, _, _, e, he => by
      simp only [passCarried, List.mem_flatMap] at he
      obtain ⟨ci, hci, he⟩ := he
      have hk : ci.2 < (cutsAt w).length := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hci)).1
      have hn : nVars (recipeC NT ws ra cutsAt (.cap w)) = (cutsAt w).length := by
        simp only [recipeC, translateRecipeCut, nVars_cutCap, List.length_map]
      rw [hn]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨by simp, by simp; omega⟩
  | .comp f g, offW, offV, ms, hW, hA, hl, e, he => by
      obtain ⟨hWf, hWg, htyped⟩ := hW
      have nV : nVars (recipeC NT ws ra cutsAt (.comp f g)) =
          nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) := by
        simp [recipeC, translateRecipeCut, nVars, CExpr.varKinds]
      rw [nV]
      simp only [passCarried, List.mem_append] at he
      rcases he with he | he
      · have := passCarried_vars f offW offV ms hWf hA.1 hl e he
        omega
      · have := passCarried_vars g _ _ _ hWg hA.2
          (by rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW offV ms hWf
              hA.1 hl,
            length_eq_of_key htyped]) e he
        omega
  | .tensor f g, offW, offV, ms, hW, hA, hl, e, he => by
      obtain ⟨hWf, hWg⟩ := hW
      have nV : nVars (recipeC NT ws ra cutsAt (.tensor f g)) =
          nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g) := by
        simp [recipeC, translateRecipeCut, nVars, CExpr.varKinds]
      rw [nV]
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      simp only [passCarried, List.mem_append] at he
      rcases he with he | he
      · have := passCarried_vars f offW offV _ hWf hA.1 (by simp [armIn]; omega) e he
        omega
      · have := passCarried_vars g _ _ _ hWg hA.2 (by simp; omega) e he
        omega

end RecipeCount

/-! ## The reader layer of a row through a reading of the members -/

section RowsReading

variable {R₀ RT : RecordDatum L} (mr : MemberReading R₀ RT) (P : DecoProgram)
  (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (pl : ℕ × Bool → mr.Lift)

namespace MemberReading

end MemberReading

end RowsReading

/-! ## The coupon nodes -/

section Coupon

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ) (rd : ℕ × Bool → List Bool)
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

/-- **The members of the runs of a coupon node**: the unit, the frame of every entering run but a read run. -/
def couponMembers (row : List (ℕ × Bool)) : List (List AccTerm) :=
  enterFrames (portSegsAt segsAt addr) rd 0 row
    (row.map fun q => List.replicate (portSegsAt segsAt addr q).length .one)

/-- Replicated unit members have the port lengths. -/
theorem forall₂_replicate_ports : ∀ row : List (ℕ × Bool),
    List.Forall₂ (fun q m => m.length = (portSegsAt segsAt addr q).length) row
      (row.map fun q => List.replicate (portSegsAt segsAt addr q).length (AccTerm.one))
  | [] => .nil
  | _ :: row => .cons (by simp) (forall₂_replicate_ports row)

/-- The coupon members have the port lengths. -/
theorem forall₂_couponMembers (row : List (ℕ × Bool)) :
    List.Forall₂ (fun q m => m.length = (portSegsAt segsAt addr q).length) row (couponMembers segsAt addr rd row) :=
  forall₂_enterFrames _ rd 0 row _ (forall₂_replicate_ports segsAt addr row)

/-- Pointwise length relations transfer between equal length functions. -/
theorem forall₂_flip_length {Lq : ℕ × Bool → ℕ} : ∀ {row : List (ℕ × Bool)} {mss : List (List AccTerm)},
    List.Forall₂ (fun q m => m.length = Lq q) row mss → List.Forall₂ (fun q m => Lq q = m.length) row mss
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons h.symm (forall₂_flip_length t)

/-- The letters of the selected words of the ports of a row, concatenated, are those of the row word. -/
theorem letters_zipWith_ports (ev : AccTerm → R.Perms) : ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    List.Forall₂ (fun q ms => SelWord.letters (DecoSel.den P D ((segSel (portSegsAt segsAt addr q) ms).map ev)) =
      (portWordAt ws (portAt addr q)).map X.letterOf) row mss →
    SelWord.letters (List.zipWith (fun q ms => DecoSel.den P D ((segSel (portSegsAt segsAt addr q) ms).map ev))
      row mss).flatten = (rowWord ws addr row).map X.letterOf
  | [], [], .nil => rfl
  | q :: row, ms :: mss, .cons h t => by
      rw [List.zipWith_cons_cons, List.flatten_cons, SelWord.letters_append, h,
        letters_zipWith_ports ev row mss t]
      simp [rowWord]

end Coupon

/-! ## The coupon nodes through a reading of the members -/

section CouponReading

variable {R₀ RT : RecordDatum L} {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d)
  (laws : RT.Laws) (X : CompressedExpansion RT.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : CExpr RT.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : CExpr RT.signature → DecoSel R₀ mr.M → SelWord RT) (pl : ℕ × Bool → mr.Lift)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ) (rd : ℕ × Bool → List Bool)
  (Rd : (ℕ → mr.M) → CExpr RT.signature → List (Fin d) → Prop)
  (Cr : CExpr RT.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  (cl : ℕ × ℕ × Bool → mr.M → mr.Lift)

end CouponReading

/-! ## The coupon nodes at one datum -/

section CouponDeco

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ) (rd : ℕ × Bool → List Bool)
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

end CouponDeco

/-! ## The owners -/

section Owner

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (isStrip : ℕ → Bool) (D : DecoReading R)
  (addr : ℕ → ℕ) (rd : ℕ × Bool → List Bool) (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

/-- **The members of the runs of an owner**: those threaded through its recipe from its empty source, split by port,
the frame of every entering run but a read run, which is the unit. -/
def ownerMembers (recipe : Recipe) (row : List (ℕ × Bool)) : List (List AccTerm) :=
  enterFrames (portSegsAt segsAt addr) rd 0 row
    (splitRuns (portSegsAt segsAt addr) row (memOut NT ws ra cutsAt segsAt cw cv recipe 0 0 []))

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hlo : D.lo = X.letterOf)
  (hD : ∀ g t, ((D.selOf g (DecoLetter.dual t)).2 : ℕ) = (D.selOf g t).2)
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  (hrl : ∀ a, NT.readLetter a = X.letterOf a)

end Owner

/-! ## The keys and variables of a recipe through a reading -/

section RecipeCountR

variable {R₀ RT : RecordDatum L} (NT : NodeTables RT.signature) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (P : DecoProgram) (PW : ℕ → DecoWord) (X : CompressedExpansion RT.signature)
  (carries : Fin RT.signature.coupons → Bool) (Lift M : Type) [Group M] (Ad : (ℕ → M) → (ℕ → M) → Prop)
  (TableOK : Lift → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)
  (wk : ℕ → Lift)

variable (hPW : ∀ a, (PW a).length = (ws.word a).length)

end RecipeCountR

/-! ## The owners through a reading of the members -/

section OwnerReading

variable {R₀ RT : RecordDatum L} (NT : NodeTables RT.signature) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (P : DecoProgram) (PW : ℕ → DecoWord) (X : CompressedExpansion RT.signature)
  (carries : Fin RT.signature.coupons → Bool)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (laws : RT.Laws)
  (letterCup : ∀ a : Letter, OExpr RT.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (isStrip : ℕ → Bool)
  (mr : MemberReading R₀ RT) (Adm : CExpr RT.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : CExpr RT.signature → DecoSel R₀ mr.M → SelWord RT) (pl lw : ℕ × Bool → mr.Lift)
  (addr : ℕ → ℕ) (rd : ℕ × Bool → List Bool)
  (Rd : (ℕ → mr.M) → CExpr RT.signature → List (Fin d) → Prop)
  (Cr : CExpr RT.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  (cl : ℕ × ℕ × Bool → mr.M → mr.Lift) (sm : Fin RT.letters → Bool)

end OwnerReading

/-! ## The owners at one datum -/

section OwnerDeco

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (isStrip : ℕ → Bool) (D : DecoReading R)
  (addr : ℕ → ℕ) (rd : ℕ × Bool → List Bool) (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hlo : D.lo = X.letterOf)
  (hD : ∀ g t, ((D.selOf g (DecoLetter.dual t)).2 : ℕ) = (D.selOf g t).2)
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  (hrl : ∀ a, NT.readLetter a = X.letterOf a)

end OwnerDeco

/-! ## The moves of the tensor products through a reading of the members -/

section TensorReading

variable {R₀ RT : RecordDatum L} (mr : MemberReading R₀ RT) (P : DecoProgram)

namespace MemberReading

end MemberReading

variable (NT : NodeTables RT.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (lw : ℕ × Bool → mr.Lift)

end TensorReading

end SymPlGH.Record.Direct
