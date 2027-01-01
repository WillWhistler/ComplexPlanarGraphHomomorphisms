module

public import SymPlGH.Even.Direct.TerminalCuts
public import SymPlGH.Even.Direct.StrandTV

/-!
# The origins of the ends of the letters of an owner recipe

See Section 14.

A letter of an owner recipe is a segment of its word; in the compiled expression of the recipe it is a run of letters,
those of the word its segment reads (`letLen`), from its place in the compiled word of its address (`letPos`). Every end
of a letter has at every offset into its run an origin in the compiled expression (`endOrig`): at the source of an atom
the input letter it reads, at the target of an atom the origin of the output letter there, read through the composites
and the tensor products as `outOrigins` reads them. At the source and the target of the recipe these are its input
letters and the origins of its output letters, a dualized letter read backwards (`endOrig_src`, `endOrig_tgt`); so the
two ends facing each other across the middle word of a composite have one origin (`endOrig_middle`,
`endOrig_middlePartner`). An output letter of a coupon keeps its origin in every context when that origin is a turn
slot, a text variable, or the input letter of a source letter that the table continues into it (`CouponOutOK`); then the
origins of the ends of a strand are never outputs of occurrences (`endOrig_inp`, `endOrig_ne_occOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- An offset into a run of `n` letters, counted from the other end when `φ`. -/
def flipOff (φ : Bool) (n k : ℕ) : ℕ := if φ then n - 1 - k else k

/-- The flipped offset stays below `n`. -/
theorem flipOff_lt {φ : Bool} {n k : ℕ} (hk : k < n) : flipOff φ n k < n := by
  unfold flipOff
  split_ifs <;> omega

/-- Flipping an offset with the flag `false` leaves it unchanged. -/
theorem flipOff_false (n k : ℕ) : flipOff false n k = k := rfl

/-- Flipping an offset twice flips by the combined flag. -/
theorem flipOff_flipOff {φ ψ : Bool} {n k : ℕ} (hk : k < n) :
    flipOff φ n (flipOff ψ n k) = flipOff (φ != ψ) n k := by
  cases φ <;> cases ψ
  · rfl
  · rfl
  · rfl
  · show n - 1 - (n - 1 - k) = k
    omega

section Origins

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)

/-- The number of compiled letters of a segment: those of the word it reads. -/
def segWidth (s : ℕ × Bool × Bool × ℕ) : ℕ := (ws.word s.1).length

/-- **The number of compiled letters of a letter of a recipe**: those of its segment. -/
def letLen (x : ℕ × ℕ) : ℕ := segWidth ws ((segs (ra x.1)).getD x.2 (0, false, false, 0))

/-- **The place of the first compiled letter of a letter of a recipe** in the compiled word at its address. -/
def letPos (x : ℕ × ℕ) : ℕ := (((segs (ra x.1)).take x.2).map (segWidth ws)).sum

/-- The compiled place of the first letter at the place `K` of a list of letters read by a recipe. -/
def runStart (L : List ((ℕ × ℕ) × Bool)) (K : ℕ) : ℕ := ((L.take K).map fun xa => letLen ws ra segs xa.1).sum

/-- **The origin of an end of a letter of a recipe at an offset into its run** (for Lemma 14.24), in
the compiled expression
of the recipe at the variable offset `vb` and the turn offset `tb`: at a coupon an input letter or the origin of an
output letter, at an identity and at a cap the input letter, at a cup the turn slot of the output letter; at a composite
and a tensor product the origin in the arm of the letter, read through the outputs of the first arm of a composite and
after the input of the first arm of a tensor product. -/
def endOrig : Recipe → ℕ → ℕ → (ℕ × ℕ) × Bool → ℕ → PosSrc
  | .coupon l s t, vb, tb, e, k =>
      if e.1.1 = s then .inp (letPos ws ra segs e.1 + k)
      else (outOrigins X ws letterCup tabOrig (couponExpr NT ws l (ra s) (ra t)) vb tb).getD
        (letPos ws ra segs e.1 + k) .occOut
  | .identity _, _, _, e, k => .inp (letPos ws ra segs e.1 + k)
  | .cup w, _, tb, e, k =>
      if e.2 then .turn (tb + (letPos ws ra segs e.1 + k))
      else .turn (tb + ((ws.word (ra w)).length + (ws.word (ra w)).length - 1 - (letPos ws ra segs e.1 + k)))
  | .cap w, _, _, e, k =>
      if e.2 then .inp ((ws.word (ra w)).length - 1 - (letPos ws ra segs e.1 + k))
      else .inp ((ws.word (ra w)).length + (letPos ws ra segs e.1 + k))
  | .comp f g, vb, tb, e, k =>
      if e.1.1 ∈ f.addresses then endOrig f vb tb e k
      else PosSrc.through (outOrigins X ws letterCup tabOrig (recipeC NT ws ra cutsAt f) vb tb)
        (endOrig g (vb + nVars (recipeC NT ws ra cutsAt f))
          (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) e k)
  | .tensor f g, vb, tb, e, k =>
      if e.1.1 ∈ f.addresses then endOrig f vb tb e k
      else PosSrc.shiftInp (inLen ws (recipeC NT ws ra cutsAt f))
        (endOrig g (vb + nVars (recipeC NT ws ra cutsAt f))
          (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) e k)

/-! ## The runs of the letters of a word -/

variable (ws0 : WordProgram)

/-- **The runs of the letters of a word are those of its segments**, when it has a letter per segment. -/
theorem map_posWord_letLen {a : ℕ} (h : (segs (ra a)).length = (ws0.word a).length) :
    (Expr.posWord ws0 a).map (letLen ws ra segs) = (segs (ra a)).map (segWidth ws) := by
  have e := Expr.map_posWord_getD ws0 a (fun b => (segs (ra b)).map (segWidth ws)) (segWidth ws (0, false, false, 0))
    (by rw [List.length_map, h])
  rw [← e]
  refine List.map_congr_left fun x _ => ?_
  simp only [letLen, List.getD_map]

/-- The position of the next letter adds the length of this letter. -/
theorem letPos_succ (x : ℕ × ℕ) (hx : x.2 < (segs (ra x.1)).length) :
    letPos ws ra segs (x.1, x.2 + 1) = letPos ws ra segs x + letLen ws ra segs x := by
  simp only [letPos, letLen, List.take_add_one, List.getElem?_eq_getElem hx, Option.toList_some, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    List.getD_eq_getElem _ _ hx]

/-- The run of a letter lies inside the compiled word of its address. -/
theorem letPos_add_letLen_le (x : ℕ × ℕ) (hx : x.2 < (segs (ra x.1)).length) :
    letPos ws ra segs x + letLen ws ra segs x ≤ ((segs (ra x.1)).map (segWidth ws)).sum := by
  rw [← letPos_succ ws ra segs x hx]
  have := List.sum_take_add_sum_drop ((segs (ra x.1)).map (segWidth ws)) (x.2 + 1)
  simp only [letPos, List.map_take] at this ⊢
  omega

/-- The run start at an index of the first part of a concatenation is that of the first part. -/
theorem runStart_append_left {L₁ L₂ : List ((ℕ × ℕ) × Bool)} {K : ℕ} (hK : K ≤ L₁.length) :
    runStart ws ra segs (L₁ ++ L₂) K = runStart ws ra segs L₁ K := by
  simp only [runStart, List.take_append_of_le_length hK]

/-- The run start at an index of the second part adds the total length of the first part. -/
theorem runStart_append_right {L₁ L₂ : List ((ℕ × ℕ) × Bool)} {K : ℕ} (hK : L₁.length ≤ K) :
    runStart ws ra segs (L₁ ++ L₂) K =
      (L₁.map fun xa => letLen ws ra segs xa.1).sum + runStart ws ra segs L₂ (K - L₁.length) := by
  simp only [runStart, List.take_append, List.take_of_length_le hK, List.map_append, List.sum_append]

/-- The block of a place of a word read forward is the place of its letter. -/
theorem runStart_posWord {a : ℕ} (h : (segs (ra a)).length = (ws0.word a).length) (b : Bool) (K : ℕ) :
    runStart ws ra segs ((Expr.posWord ws0 a).map fun x => (x, b)) K = letPos ws ra segs (a, K) := by
  simp only [runStart, letPos, List.map_take, List.map_map, Function.comp_def]
  rw [← map_posWord_letLen ws ra segs ws0 h]

/-- The block of a place of a word read dualized and backwards is the rest of the word after its letter. -/
theorem runStart_posWord_dual {a : ℕ} (h : (segs (ra a)).length = (ws0.word a).length) (K : ℕ) :
    runStart ws ra segs ((Expr.posWord ws0 a).map fun x => (x, true)).reverse K +
      letPos ws ra segs (a, (ws0.word a).length - K) = ((segs (ra a)).map (segWidth ws)).sum := by
  have e := map_posWord_letLen ws ra segs ws0 h
  have hl : ((segs (ra a)).map (segWidth ws)).length = (ws0.word a).length := by rw [List.length_map, h]
  simp only [runStart, letPos, List.map_take, List.map_reverse, List.map_map, Function.comp_def]
  rw [show ((Expr.posWord ws0 a).map fun x => letLen ws ra segs x) = (segs (ra a)).map (segWidth ws) from e,
    List.take_reverse, List.sum_reverse, hl, Nat.add_comm]
  exact List.sum_take_add_sum_drop _ _

/-! ## The runs at the source and the target of a recipe -/

variable (P : DecoProgram) (carries : Fin R.signature.coupons → Bool)

/-- The segment word has the total width of the segments. -/
theorem length_segDecoWord_segWidth (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) :
    ∀ l : List (ℕ × Bool × Bool × ℕ), (segDecoWord P l).length = (l.map (segWidth ws)).sum
  | [] => rfl
  | s :: l => by
      have h := length_segDecoWord_segWidth hws l
      have hs : P.len s.1 = segWidth ws s := by
        rw [segWidth, ← hws, List.length_map]
        rfl
      simp only [segDecoWord, List.map_cons, List.flatten_cons, List.length_append, length_decoWordAt,
        List.sum_cons] at h ⊢
      rw [h, hs]

/-- **The runs of the letters of a word labelled by its segments make up its compiled word.** -/
theorem sum_segWidth_of_word (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {l : List (ℕ × Bool × Bool × ℕ)}
    {A : ℕ} (h : segDecoWord P l = P.word A) : (l.map (segWidth ws)).sum = (ws.word A).length := by
  rw [← length_segDecoWord_segWidth ws P hws l, h, ← hws, List.length_map]

/-- **The segments of the source of a recipe have the runs of the letters of its source.** -/
theorem segSrc_segWidth : ∀ r : Recipe, (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
    (r.segSrc segs ra).map (segWidth ws) = (Expr.srcPos ws0 r).map fun xa => letLen ws ra segs xa.1
  | .coupon _ s _, h => by
      simp only [Expr.segSrc, Expr.srcPos, List.map_map, Function.comp_def]
      exact (map_posWord_letLen ws ra segs ws0 (h s (by simp [Expr.addresses]))).symm
  | .identity w, h => by
      simp only [Expr.segSrc, Expr.srcPos, List.map_map, Function.comp_def]
      exact (map_posWord_letLen ws ra segs ws0 (h w (by simp [Expr.addresses]))).symm
  | .cup _, _ => rfl
  | .cap w, h => by
      have e := map_posWord_letLen ws ra segs ws0 (h w (by simp [Expr.addresses]))
      simp only [Expr.segSrc, Expr.srcPos, dualSegs, List.map_append, List.map_reverse, List.map_map,
        Function.comp_def]
      rw [show List.map (fun x => segWidth ws (x.1, !x.2.1, !x.2.2.1, x.2.2.2)) (segs (ra w)) =
        List.map (segWidth ws) (segs (ra w)) from rfl, ← e]
  | .comp f _, h => by
      simp only [Expr.segSrc, Expr.srcPos]
      exact segSrc_segWidth f fun a ha => h a (List.mem_append_left _ ha)
  | .tensor f g, h => by
      simp only [Expr.segSrc, Expr.srcPos, List.map_append]
      rw [segSrc_segWidth f fun a ha => h a (List.mem_append_left _ ha),
        segSrc_segWidth g fun a ha => h a (List.mem_append_right _ ha)]

/-- **The segments of the target of a recipe have the runs of the letters of its target.** -/
theorem segTgt_segWidth : ∀ r : Recipe, (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
    (r.segTgt segs ra).map (segWidth ws) = (Expr.tgtPos ws0 r).map fun xa => letLen ws ra segs xa.1
  | .coupon _ _ t, h => by
      simp only [Expr.segTgt, Expr.tgtPos, List.map_map, Function.comp_def]
      exact (map_posWord_letLen ws ra segs ws0 (h t (by simp [Expr.addresses]))).symm
  | .identity w, h => by
      simp only [Expr.segTgt, Expr.tgtPos, List.map_map, Function.comp_def]
      exact (map_posWord_letLen ws ra segs ws0 (h w (by simp [Expr.addresses]))).symm
  | .cup w, h => by
      have e := map_posWord_letLen ws ra segs ws0 (h w (by simp [Expr.addresses]))
      simp only [Expr.segTgt, Expr.tgtPos, dualSegs, List.map_append, List.map_reverse, List.map_map,
        Function.comp_def]
      rw [show List.map (fun x => segWidth ws (x.1, !x.2.1, !x.2.2.1, x.2.2.2)) (segs (ra w)) =
        List.map (segWidth ws) (segs (ra w)) from rfl, ← e]
  | .cap _, _ => rfl
  | .comp _ g, h => by
      simp only [Expr.segTgt, Expr.tgtPos]
      exact segTgt_segWidth g fun a ha => h a (List.mem_append_right _ ha)
  | .tensor f g, h => by
      simp only [Expr.segTgt, Expr.tgtPos, List.map_append]
      rw [segTgt_segWidth f fun a ha => h a (List.mem_append_left _ ha),
        segTgt_segWidth g fun a ha => h a (List.mem_append_right _ ha)]

/-- **The input of the compiled expression of a recipe has the runs of the letters of its source.** -/
theorem inLen_letLen (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (r : Recipe)
    (hlen : ∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r) :
    inLen ws (recipeC NT ws ra cutsAt r) = ((Expr.srcPos ws0 r).map fun xa => letLen ws ra segs xa.1).sum := by
  rw [inLen_recipeC NT ws ra cutsAt segs P X carries hws r hW, length_segDecoWord_segWidth ws P hws,
    segSrc_segWidth ws ra segs ws0 r hlen]

/-- A cut cap has no output origins. -/
theorem outOrigins_cutCap (letter : ℕ × Bool → Fin R.letters) (A : ℕ) :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (vb tb : ℕ), outOrigins X ws letterCup tabOrig (cutCap letter A ts) vb tb = []
  | [], _, _ => rfl
  | t :: ts, vb, tb => by
      simp only [cutCap, outOrigins, outOrigins_cutCap letter A ts, List.map_nil]

/-- **The output of the compiled expression of a recipe has the runs of the letters of its target**, when its coupons
have as many output origins as their target words have letters. -/
theorem length_outOrigins_letLen (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) :
    ∀ (r : Recipe) (vb tb : ℕ), (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
      WordsOK NT ws ra cutsAt segs P X carries r →
      (∀ c ∈ recipeTriples r, ∀ vb tb, (outOrigins X ws letterCup tabOrig
        (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length) →
      (outOrigins X ws letterCup tabOrig (recipeC NT ws ra cutsAt r) vb tb).length =
        ((Expr.tgtPos ws0 r).map fun xa => letLen ws ra segs xa.1).sum
  | .coupon l s t, vb, tb, hlen, hW, hcl => by
      have e := map_posWord_letLen ws ra segs ws0 (hlen t (by simp [Expr.addresses]))
      simp only [recipeC, translateRecipeCut, Expr.tgtPos, List.map_map, Function.comp_def]
      rw [hcl (l, s, t) (by simp [recipeTriples]) vb tb, ← sum_segWidth_of_word ws P hws hW.2.1, ← e]
  | .identity w, _, _, hlen, hW, _ => by
      have e := map_posWord_letLen ws ra segs ws0 (hlen w (by simp [Expr.addresses]))
      simp only [recipeC, translateRecipeCut, outOrigins, Expr.tgtPos, List.map_map, Function.comp_def,
        List.length_map, List.length_range, portWordAt, Bool.false_eq_true, ↓reduceIte]
      rw [← sum_segWidth_of_word ws P hws hW, ← e]
  | .cup w, _, tb, hlen, hW, _ => by
      have e := map_posWord_letLen ws ra segs ws0 (hlen w (by simp [Expr.addresses]))
      simp only [recipeC, translateRecipeCut, outOrigins, Expr.tgtPos, List.map_append, List.map_reverse,
        List.map_map, Function.comp_def, List.length_map, List.length_range, portWordAt, Bool.false_eq_true,
        ↓reduceIte, List.sum_append, List.sum_reverse]
      rw [← sum_segWidth_of_word ws P hws hW, ← e]
  | .cap w, vb, tb, _, _, _ => by
      simp only [recipeC, translateRecipeCut, outOrigins_cutCap, Expr.tgtPos, List.map_nil, List.sum_nil,
        List.length_nil]
  | .comp f g, vb, tb, hlen, hW, hcl => by
      simp only [recipeC, translateRecipeCut, outOrigins, List.length_map, Expr.tgtPos]
      exact length_outOrigins_letLen hws g _ _ (fun a ha => hlen a (List.mem_append_right _ ha)) hW.2.1
        (fun c hc => hcl c (List.mem_append_right _ hc))
  | .tensor f g, vb, tb, hlen, hW, hcl => by
      simp only [recipeC, translateRecipeCut, outOrigins, List.length_append, List.length_map, Expr.tgtPos,
        List.map_append, List.sum_append]
      rw [length_outOrigins_letLen hws f _ _ (fun a ha => hlen a (List.mem_append_left _ ha)) hW.1
          (fun c hc => hcl c (List.mem_append_left _ hc)),
        length_outOrigins_letLen hws g _ _ (fun a ha => hlen a (List.mem_append_right _ ha)) hW.2
          (fun c hc => hcl c (List.mem_append_right _ hc))]

/-- An entry of the tagged positions of a word is the end at that index. -/
theorem getElem?_posWord_map {a K : ℕ} {b : Bool} {xc : (ℕ × ℕ) × Bool}
    (h : ((Expr.posWord ws0 a).map fun x => (x, b))[K]? = some xc) :
    xc = ((a, K), b) ∧ K < (ws0.word a).length := by
  by_cases hK : K < (ws0.word a).length
  · simp [Expr.posWord, hK] at h
    exact ⟨h.symm, hK⟩
  · simp [Expr.posWord, hK] at h

/-- The run start plus the length of a run is at most the total length. -/
theorem runStart_add_letLen_le {L : List ((ℕ × ℕ) × Bool)} {K : ℕ} {x : ℕ × ℕ} {a : Bool}
    (h : L[K]? = some (x, a)) :
    runStart ws ra segs L K + letLen ws ra segs x ≤ (L.map fun xa => letLen ws ra segs xa.1).sum := by
  have hK := (List.getElem?_eq_some_iff.mp h).1
  have e : runStart ws ra segs L (K + 1) = runStart ws ra segs L K + letLen ws ra segs x := by
    simp only [runStart, List.take_add_one, h, Option.toList_some, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have := List.sum_take_add_sum_drop (L.map fun xa => letLen ws ra segs xa.1) (K + 1)
  simp only [runStart, List.map_take] at e this ⊢
  omega

/-- **The origins of the ends at the source of a recipe are its input letters** (Lemma 14.34): at every offset into its
run, the end of the letter at the source place `K` has as origin the input letter at that offset in its block,
counted backwards when the letter is read dualized. -/
theorem endOrig_src (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) :
    ∀ (r : Recipe), r.addresses.Nodup → (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
      WordsOK NT ws ra cutsAt segs P X carries r →
      ∀ (vb tb K : ℕ) (x : ℕ × ℕ) (a : Bool), (Expr.srcPos ws0 r)[K]? = some (x, a) →
        ∀ k < letLen ws ra segs x, endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb (x, a) k =
          .inp (runStart ws ra segs (Expr.srcPos ws0 r) K + flipOff a (letLen ws ra segs x) k)
  | .coupon l s t, _, hlen, _, vb, tb, K, x, a, hK, k, _ => by
      obtain ⟨he, -⟩ := getElem?_posWord_map ws0 hK
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [endOrig, ↓reduceIte, Expr.srcPos]
      rw [runStart_posWord ws ra segs ws0 (hlen s (by simp [Expr.addresses]))]
      rfl
  | .identity w, _, hlen, _, vb, tb, K, x, a, hK, k, _ => by
      obtain ⟨he, -⟩ := getElem?_posWord_map ws0 hK
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [endOrig, Expr.srcPos]
      rw [runStart_posWord ws ra segs ws0 (hlen w (by simp [Expr.addresses]))]
      rfl
  | .cup _, _, _, _, _, _, K, _, _, hK, _, _ => by simp [Expr.srcPos] at hK
  | .cap w, _, hlen, hW, vb, tb, K, x, a, hK, k, hk => by
      have hl := hlen w (by simp [Expr.addresses])
      have hN := sum_segWidth_of_word ws P hws hW.1
      have hn : ((Expr.posWord ws0 w).map fun x => (x, true)).reverse.length = (ws0.word w).length := by
        simp [Expr.length_posWord]
      simp only [Expr.srcPos] at hK ⊢
      by_cases hKn : K < (ws0.word w).length
      · rw [List.getElem?_append_left (by rw [hn]; exact hKn),
          List.getElem?_reverse (by rw [← List.length_reverse, hn]; exact hKn)] at hK
        obtain ⟨he, -⟩ := getElem?_posWord_map ws0 hK
        simp only [Prod.mk.injEq, List.length_map, Expr.length_posWord] at he
        obtain ⟨rfl, rfl⟩ := he
        simp only [endOrig, ↓reduceIte, flipOff]
        rw [runStart_append_left ws ra segs (by rw [hn]; omega)]
        have hd := runStart_posWord_dual ws ra segs ws0 hl K
        have hs := letPos_succ ws ra segs (w, (ws0.word w).length - 1 - K) (by simp only; omega)
        have hle := letPos_add_letLen_le ws ra segs (w, (ws0.word w).length - 1 - K) (by simp only; omega)
        simp only at hs hle
        rw [show (ws0.word w).length - 1 - K + 1 = (ws0.word w).length - K by omega] at hs
        congr 1
        omega
      · rw [List.getElem?_append_right (by rw [hn]; omega), hn] at hK
        obtain ⟨he, -⟩ := getElem?_posWord_map ws0 hK
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simp only [endOrig, Bool.false_eq_true, ↓reduceIte, flipOff]
        rw [runStart_append_right ws ra segs (by rw [hn]; omega), hn,
          runStart_posWord ws ra segs ws0 hl]
        have hD : (List.map (fun xa => letLen ws ra segs xa.1)
            ((Expr.posWord ws0 w).map fun x => (x, true)).reverse).sum = (ws.word (ra w)).length := by
          rw [List.map_reverse, List.sum_reverse, List.map_map, ← hN, ← map_posWord_letLen ws ra segs ws0 hl]
          rfl
        rw [hD, Nat.add_assoc]
  | .comp f g, hnd, hlen, hW, vb, tb, K, x, a, hK, k, hk => by
      have hx : x.1 ∈ f.addresses := by
        obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp (Expr.srcPos_mem ws0 f _ (List.mem_of_getElem? hK))
        rw [((Expr.mem_posWord ws0).mp hxb).1]
        exact hb
      simp only [endOrig, hx, ↓reduceIte, Expr.srcPos] at hK ⊢
      exact endOrig_src hws f (List.nodup_append.mp hnd).1 (fun b hb => hlen b (List.mem_append_left _ hb)) hW.1
        vb tb K x a hK k hk
  | .tensor f g, hnd, hlen, hW, vb, tb, K, x, a, hK, k, hk => by
      have hlf := fun b hb => hlen b (List.mem_append_left (Expr.addresses g) hb)
      have hlg := fun b hb => hlen b (List.mem_append_right (Expr.addresses f) hb)
      simp only [Expr.srcPos] at hK ⊢
      by_cases hKf : K < (Expr.srcPos ws0 f).length
      · rw [List.getElem?_append_left hKf] at hK
        have hx : x.1 ∈ f.addresses := by
          obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp (Expr.srcPos_mem ws0 f _ (List.mem_of_getElem? hK))
          rw [((Expr.mem_posWord ws0).mp hxb).1]
          exact hb
        simp only [endOrig, hx, ↓reduceIte]
        rw [runStart_append_left ws ra segs hKf.le]
        exact endOrig_src hws f (List.nodup_append.mp hnd).1 hlf hW.1 vb tb K x a hK k hk
      · rw [List.getElem?_append_right (by omega)] at hK
        have hxg : x.1 ∈ g.addresses := by
          obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp (Expr.srcPos_mem ws0 g _ (List.mem_of_getElem? hK))
          rw [((Expr.mem_posWord ws0).mp hxb).1]
          exact hb
        have hx : x.1 ∉ f.addresses := fun h => List.disjoint_of_nodup_append hnd h hxg
        simp only [endOrig, hx, ↓reduceIte]
        rw [endOrig_src hws g (List.nodup_append.mp hnd).2.1 hlg hW.2 _ _ _ x a hK k hk,
          runStart_append_right ws ra segs (by omega), inLen_letLen NT ws ra cutsAt segs X ws0 P carries hws f hlf
            hW.1]
        simp only [PosSrc.shiftInp]
        congr 1
        omega

/-- **The origins of the ends at the target of a recipe are the origins of its output letters** (for
Lemma 14.24): at every
offset into its run, the end of the letter at the target place `K` has as origin that of the output letter at that
offset in its block, counted backwards when the letter is read dualized. -/
theorem endOrig_tgt (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) :
    ∀ (r : Recipe), r.addresses.Nodup → (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
      WordsOK NT ws ra cutsAt segs P X carries r →
      (∀ c ∈ recipeTriples r, ∀ vb tb, (outOrigins X ws letterCup tabOrig
        (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length) →
      ∀ (vb tb K : ℕ) (x : ℕ × ℕ) (a : Bool), (Expr.tgtPos ws0 r)[K]? = some (x, a) →
        ∀ k < letLen ws ra segs x, endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb (x, !a) k =
          (outOrigins X ws letterCup tabOrig (recipeC NT ws ra cutsAt r) vb tb).getD
            (runStart ws ra segs (Expr.tgtPos ws0 r) K + flipOff a (letLen ws ra segs x) k) .occOut
  | .coupon l s t, hnd, hlen, _, _, vb, tb, K, x, a, hK, k, _ => by
      obtain ⟨he, -⟩ := getElem?_posWord_map ws0 hK
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hst : t ≠ s := by
        intro h
        subst h
        simp [Expr.addresses] at hnd
      simp only [endOrig, hst, ↓reduceIte, Expr.tgtPos, recipeC, translateRecipeCut]
      rw [runStart_posWord ws ra segs ws0 (hlen t (by simp [Expr.addresses]))]
      rfl
  | .identity w, _, hlen, hW, _, vb, tb, K, x, a, hK, k, hk => by
      obtain ⟨he, hKn⟩ := getElem?_posWord_map ws0 hK
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hl := hlen w (by simp [Expr.addresses])
      have hN := sum_segWidth_of_word ws P hws hW
      have hle := letPos_add_letLen_le ws ra segs (w, K) (by simp only; omega)
      simp only at hle hk
      simp only [endOrig, Expr.tgtPos, recipeC, translateRecipeCut, outOrigins]
      rw [runStart_posWord ws ra segs ws0 hl]
      simp only [flipOff, Bool.false_eq_true, ↓reduceIte, portWordAt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      rfl
  | .cup w, _, hlen, hW, _, vb, tb, K, x, a, hK, k, hk => by
      have hl := hlen w (by simp [Expr.addresses])
      have hN := sum_segWidth_of_word ws P hws hW
      have hnW : ((Expr.posWord ws0 w).map fun x => (x, false)).length = (ws0.word w).length := by
        simp [Expr.length_posWord]
      have hW' : (List.map (fun xa => letLen ws ra segs xa.1)
          ((Expr.posWord ws0 w).map fun x => (x, false))).sum = (ws.word (ra w)).length := by
        rw [List.map_map, ← hN, ← map_posWord_letLen ws ra segs ws0 hl]
        rfl
      simp only [Expr.tgtPos] at hK ⊢
      simp only [recipeC, translateRecipeCut, outOrigins, portWordAt, Bool.false_eq_true, ↓reduceIte]
      by_cases hKn : K < (ws0.word w).length
      · rw [List.getElem?_append_left (by rw [hnW]; exact hKn)] at hK
        obtain ⟨he, -⟩ := getElem?_posWord_map ws0 hK
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hle := letPos_add_letLen_le ws ra segs (w, K) (by simp only; omega)
        simp only at hle hk
        simp only [endOrig, Bool.not_false, ↓reduceIte, flipOff, Bool.false_eq_true]
        rw [runStart_append_left ws ra segs (by rw [hnW]; omega), runStart_posWord ws ra segs ws0 hl,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
        rfl
      · rw [List.getElem?_append_right (by rw [hnW]; omega), hnW] at hK
        have hKlt : K - (ws0.word w).length < (ws0.word w).length := by
          have := (List.getElem?_eq_some_iff.mp hK).1
          simpa [Expr.length_posWord] using this
        rw [List.getElem?_reverse (by simpa [Expr.length_posWord] using hKlt)] at hK
        obtain ⟨he, -⟩ := getElem?_posWord_map ws0 hK
        simp only [Prod.mk.injEq, List.length_map, Expr.length_posWord] at he
        obtain ⟨rfl, rfl⟩ := he
        have hle := letPos_add_letLen_le ws ra segs
          (w, (ws0.word w).length - 1 - (K - (ws0.word w).length)) (by simp only; omega)
        have hs := letPos_succ ws ra segs
          (w, (ws0.word w).length - 1 - (K - (ws0.word w).length)) (by simp only; omega)
        have hd := runStart_posWord_dual ws ra segs ws0 hl (K - (ws0.word w).length)
        simp only at hle hs hk
        rw [show (ws0.word w).length - 1 - (K - (ws0.word w).length) + 1 =
          (ws0.word w).length - (K - (ws0.word w).length) by omega] at hs
        simp only [endOrig, Bool.not_true, Bool.false_eq_true, ↓reduceIte, flipOff]
        rw [runStart_append_right ws ra segs (by rw [hnW]; omega), hnW, hW', List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range (by omega)]
        simp only [Option.map_some, Option.getD_some, PosSrc.turn.injEq]
        omega
  | .cap _, _, _, _, _, _, _, K, _, _, hK, _, _ => by simp [Expr.tgtPos] at hK
  | .comp f g, hnd, hlen, hW, hcl, vb, tb, K, x, a, hK, k, hk => by
      have hxg : x.1 ∈ g.addresses := by
        obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp (Expr.tgtPos_mem ws0 g _ (List.mem_of_getElem? hK))
        rw [((Expr.mem_posWord ws0).mp hxb).1]
        exact hb
      have hx : x.1 ∉ f.addresses := fun h => List.disjoint_of_nodup_append hnd h hxg
      simp only [Expr.tgtPos] at hK ⊢
      simp only [endOrig, hx, ↓reduceIte]
      rw [endOrig_tgt hws g (List.nodup_append.mp hnd).2.1 (fun b hb => hlen b (List.mem_append_right _ hb)) hW.2.1
        (fun c hc => hcl c (List.mem_append_right _ hc)) _ _ K x a hK k hk]
      simp only [recipeC, translateRecipeCut, outOrigins]
      rw [getD_map_occOut _ rfl]
  | .tensor f g, hnd, hlen, hW, hcl, vb, tb, K, x, a, hK, k, hk => by
      have hlf := fun b hb => hlen b (List.mem_append_left (Expr.addresses g) hb)
      have hlg := fun b hb => hlen b (List.mem_append_right (Expr.addresses f) hb)
      have hclf := fun c hc => hcl c (List.mem_append_left (recipeTriples g) hc)
      have hclg := fun c hc => hcl c (List.mem_append_right (recipeTriples f) hc)
      have hLf := length_outOrigins_letLen NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries hws f vb tb hlf
        hW.1 hclf
      simp only [Expr.tgtPos] at hK ⊢
      by_cases hKf : K < (Expr.tgtPos ws0 f).length
      · rw [List.getElem?_append_left hKf] at hK
        have hx : x.1 ∈ f.addresses := by
          obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp (Expr.tgtPos_mem ws0 f _ (List.mem_of_getElem? hK))
          rw [((Expr.mem_posWord ws0).mp hxb).1]
          exact hb
        have hb := runStart_add_letLen_le ws ra segs hK
        have hfl := flipOff_lt (φ := a) hk
        simp only [endOrig, hx, ↓reduceIte]
        rw [endOrig_tgt hws f (List.nodup_append.mp hnd).1 hlf hW.1 hclf vb tb K x a hK k hk,
          runStart_append_left ws ra segs hKf.le]
        simp only [recipeC, translateRecipeCut, outOrigins]
        rw [getD_append_occOut]
        split_ifs with hc
        · rfl
        · exact absurd (by rw [hLf]; omega) hc
      · rw [List.getElem?_append_right (by omega)] at hK
        have hxg : x.1 ∈ g.addresses := by
          obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp (Expr.tgtPos_mem ws0 g _ (List.mem_of_getElem? hK))
          rw [((Expr.mem_posWord ws0).mp hxb).1]
          exact hb
        have hx : x.1 ∉ f.addresses := fun h => List.disjoint_of_nodup_append hnd h hxg
        simp only [endOrig, hx, ↓reduceIte]
        rw [endOrig_tgt hws g (List.nodup_append.mp hnd).2.1 hlg hW.2 hclg _ _ _ x a hK k hk,
          runStart_append_right ws ra segs (by omega)]
        simp only [recipeC, translateRecipeCut, outOrigins]
        rw [getD_append_occOut]
        split_ifs with hc
        · exact absurd hc (by rw [hLf]; omega)
        · rw [getD_map_occOut _ rfl, hLf]
          congr 2
          omega

/-- **The letters facing each other across the middle word of a composite have runs of one length**, their segments
reading words at one address. -/
theorem letLen_middle {f g : Recipe}
    (hlen : ∀ a ∈ (Expr.comp f g).addresses, (segs (ra a)).length = (ws0.word a).length)
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.comp f g)) :
    ((Expr.tgtPos ws0 f).map fun xa => letLen ws ra segs xa.1) =
      (Expr.srcPos ws0 g).map fun xa => letLen ws ra segs xa.1 := by
  rw [← segTgt_segWidth ws ra segs ws0 f fun c hc => hlen c (List.mem_append_left _ hc),
    ← segSrc_segWidth ws ra segs ws0 g fun c hc => hlen c (List.mem_append_right _ hc)]
  have := congrArg (List.map fun q : ℕ × Bool × Bool => (ws.word q.1).length) hW.2.2
  simp only [List.map_map, Function.comp_def, segKey] at this
  exact this

/-- **The two ends facing each other across the middle word of a composite have one origin** (Section 14), at offsets
counted backwards when exactly one of the two letters is read dualized: the end of the first arm has the origin of an
output letter of the first arm, which the second arm reads at its input. -/
theorem endOrig_middle (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {f g : Recipe}
    (hnd : (Expr.comp f g).addresses.Nodup)
    (hlen : ∀ a ∈ (Expr.comp f g).addresses, (segs (ra a)).length = (ws0.word a).length)
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.comp f g))
    (hcl : ∀ c ∈ recipeTriples (.comp f g), ∀ vb tb, (outOrigins X ws letterCup tabOrig
      (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length)
    {K : ℕ} {x y : ℕ × ℕ} {a b : Bool} (hx : (Expr.tgtPos ws0 f)[K]? = some (x, a))
    (hy : (Expr.srcPos ws0 g)[K]? = some (y, b)) (vb tb : ℕ) :
    letLen ws ra segs y = letLen ws ra segs x ∧ ∀ k < letLen ws ra segs x,
      endOrig NT ws ra cutsAt segs X letterCup tabOrig (.comp f g) vb tb (x, !a) k =
        endOrig NT ws ra cutsAt segs X letterCup tabOrig (.comp f g) vb tb (y, b)
          (flipOff (a != b) (letLen ws ra segs x) k) := by
  have hlf := fun c hc => hlen c (List.mem_append_left (Expr.addresses g) hc)
  have hlg := fun c hc => hlen c (List.mem_append_right (Expr.addresses f) hc)
  have hL := letLen_middle NT ws ra cutsAt segs X ws0 P carries hlen hW
  have hyx : letLen ws ra segs y = letLen ws ra segs x := by
    have := congrArg (fun l : List ℕ => l[K]?) hL
    simp only [List.getElem?_map, hx, hy, Option.map_some, Option.some.injEq] at this
    exact this.symm
  have hB : runStart ws ra segs (Expr.tgtPos ws0 f) K = runStart ws ra segs (Expr.srcPos ws0 g) K := by
    simp only [runStart, List.map_take, hL]
  have hxf : x.1 ∈ f.addresses := by
    obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp (Expr.tgtPos_mem ws0 f _ (List.mem_of_getElem? hx))
    rw [((Expr.mem_posWord ws0).mp hxc).1]
    exact hc
  have hyg : y.1 ∈ g.addresses := by
    obtain ⟨c, hc, hyc⟩ := List.mem_flatMap.mp (Expr.srcPos_mem ws0 g _ (List.mem_of_getElem? hy))
    rw [((Expr.mem_posWord ws0).mp hyc).1]
    exact hc
  have hyf : y.1 ∉ f.addresses := fun h => List.disjoint_of_nodup_append hnd h hyg
  refine ⟨hyx, fun k hk => ?_⟩
  have hk' : flipOff (a != b) (letLen ws ra segs x) k < letLen ws ra segs y := by
    rw [hyx]
    exact flipOff_lt hk
  simp only [endOrig, hxf, hyf, ↓reduceIte]
  rw [endOrig_tgt NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries hws f (List.nodup_append.mp hnd).1 hlf
      hW.1 (fun c hc => hcl c (List.mem_append_left _ hc)) vb tb K x a hx k hk,
    endOrig_src NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries hws g (List.nodup_append.mp hnd).2.1 hlg
      hW.2.1 _ _ K y b hy _ hk', hyx, flipOff_flipOff hk, hB]
  simp only [PosSrc.through]
  congr 3
  cases a <;> cases b <;> rfl

/-! ## The partners through the joins and the input letters as origins -/

/-- **Partners across the middle word of a composite have one origin** (Section 14), at offsets counted backwards when
exactly one of the two letters is read dualized: an end at the target of the first arm and the end at its place in the
source of the second arm. -/
theorem endOrig_middlePartner (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {f g : Recipe}
    (hnd : (Expr.comp f g).addresses.Nodup)
    (hlen : ∀ a ∈ (Expr.comp f g).addresses, (segs (ra a)).length = (ws0.word a).length)
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.comp f g))
    (hcl : ∀ c ∈ recipeTriples (.comp f g), ∀ vb tb, (outOrigins X ws letterCup tabOrig
      (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length)
    {e e' : (ℕ × ℕ) × Bool}
    (h : (if e ∈ Expr.tgtEnds ws0 f then (Expr.srcEnds ws0 g)[(Expr.tgtEnds ws0 f).idxOf e]?
      else if e ∈ Expr.srcEnds ws0 g then (Expr.tgtEnds ws0 f)[(Expr.srcEnds ws0 g).idxOf e]? else none) = some e')
    (vb tb : ℕ) :
    letLen ws ra segs e'.1 = letLen ws ra segs e.1 ∧ ∀ k < letLen ws ra segs e.1,
      endOrig NT ws ra cutsAt segs X letterCup tabOrig (.comp f g) vb tb e k =
        endOrig NT ws ra cutsAt segs X letterCup tabOrig (.comp f g) vb tb e'
          (flipOff (e.2 == e'.2) (letLen ws ra segs e.1) k) := by
  have hbool : ∀ p q : Bool, ((!p) != q) = (p == q) := by decide
  split_ifs at h with h1 h2
  · have hK := Expr.tgtPos_of_tgtEnds ws0 (List.getElem?_eq_some_iff.mpr
      ⟨List.idxOf_lt_length_of_mem h1, List.getElem_idxOf _⟩)
    have hK' : (Expr.srcPos ws0 g)[(Expr.tgtEnds ws0 f).idxOf e]? = some (e'.1, e'.2) := h
    obtain ⟨hl, hm⟩ := endOrig_middle NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries hws hnd hlen hW hcl hK
      hK' vb tb
    refine ⟨hl, fun k hk => ?_⟩
    have := hm k hk
    rw [Bool.not_not, hbool] at this
    exact this
  · have hK' := Expr.tgtPos_of_tgtEnds ws0 h
    have hK : (Expr.srcPos ws0 g)[(Expr.srcEnds ws0 g).idxOf e]? = some (e.1, e.2) :=
      List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_of_mem h2, List.getElem_idxOf _⟩
    obtain ⟨hl, hm⟩ := endOrig_middle NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries hws hnd hlen hW hcl hK'
      hK vb tb
    refine ⟨hl.symm, fun k hk => ?_⟩
    rw [hl] at hk ⊢
    have := hm _ (flipOff_lt (φ := e.2 == e'.2) hk)
    rw [Bool.not_not, flipOff_flipOff hk,
      show (((!e'.2) != e.2) != (e.2 == e'.2)) = false by cases e.2 <;> cases e'.2 <;> rfl, flipOff_false] at this
    exact this.symm

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The origin of an output letter of a coupon at an offset stays an origin in every context**
(for Lemma 14.24): a turn
slot or a text variable, or the input letter of the source letter that the table continues into it, at an offset into
its run. -/
def CouponOutOK (c : ℕ × ℕ × ℕ) (x : ℕ × ℕ) (k vb tb : ℕ) : Prop :=
  ((outOrigins X ws letterCup tabOrig (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).getD
      (letPos ws ra segs x + k) .occOut).IsTV ∨
    ∃ i k', i < (ws0.word c.2.1).length ∧ Expr.Joins ws0 listOne tsrc (.coupon c.1 c.2.1 c.2.2) x (c.2.1, i) false ∧
      k' < letLen ws ra segs (c.2.1, i) ∧
      (outOrigins X ws letterCup tabOrig (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).getD
        (letPos ws ra segs x + k) .occOut = .inp (letPos ws ra segs (c.2.1, i) + k')

/-- **An input letter of the second arm of a composite is the end of a letter of the first arm at the middle word**:
the origin of the output letter of the first arm that the second arm reads at the input letter of its source place `K`
is the origin of the facing end of the first arm, a letter of every set of letters closed under the strands that holds
the letter of the second arm. -/
theorem middle_source (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (S : ℕ × ℕ → Prop) {f g : Recipe}
    (hnd : (Expr.comp f g).addresses.Nodup)
    (hlen : ∀ a ∈ (Expr.comp f g).addresses, (segs (ra a)).length = (ws0.word a).length)
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.comp f g))
    (hcl : ∀ c ∈ recipeTriples (.comp f g), ∀ vb tb, (outOrigins X ws letterCup tabOrig
      (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length)
    (hS : ∀ x y, S x → Expr.Linked ws0 listOne tsrc (.comp f g) x y → S y)
    {K : ℕ} {y : ℕ × ℕ} {b : Bool} (hy : (Expr.srcPos ws0 g)[K]? = some (y, b)) (hSy : S y) {k' : ℕ}
    (hk' : k' < letLen ws ra segs y) (vb tb : ℕ) :
    ∃ x a k₂, x ∈ Expr.positions ws0 f ∧ S x ∧ k₂ < letLen ws ra segs x ∧
      (outOrigins X ws letterCup tabOrig (recipeC NT ws ra cutsAt f) vb tb).getD
        (runStart ws ra segs (Expr.srcPos ws0 g) K + flipOff b (letLen ws ra segs y) k') .occOut =
        endOrig NT ws ra cutsAt segs X letterCup tabOrig f vb tb (x, !a) k₂ := by
  have hL := letLen_middle NT ws ra cutsAt segs X ws0 P carries hlen hW
  have hlenK : K < (Expr.tgtPos ws0 f).length := by
    have := congrArg List.length hL
    simp only [List.length_map] at this
    rw [this]
    exact (List.getElem?_eq_some_iff.mp hy).1
  obtain ⟨⟨x, a⟩, hx⟩ : ∃ xa, (Expr.tgtPos ws0 f)[K]? = some xa := ⟨_, List.getElem?_eq_getElem hlenK⟩
  obtain ⟨hyx, -⟩ := endOrig_middle NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries hws hnd hlen hW hcl hx hy
    vb tb
  have hSx : S x := hS y x hSy (Relation.EqvGen.symm _ _
    (Relation.EqvGen.rel _ _ ⟨a != b, Or.inr (Or.inr ⟨K, a, b, hx, hy, rfl⟩)⟩))
  have hkx : k' < letLen ws ra segs x := by rw [← hyx]; exact hk'
  have hBK : runStart ws ra segs (Expr.tgtPos ws0 f) K = runStart ws ra segs (Expr.srcPos ws0 g) K := by
    simp only [runStart, List.map_take, hL]
  have hxf : x ∈ Expr.positions ws0 f := Expr.tgtPos_mem ws0 f _ (List.mem_of_getElem? hx)
  refine ⟨x, a, flipOff (a != b) (letLen ws ra segs x) k', hxf, hSx, flipOff_lt hkx, ?_⟩
  rw [endOrig_tgt NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries hws f (List.nodup_append.mp hnd).1
    (fun c hc => hlen c (List.mem_append_left _ hc)) hW.1 (fun c hc => hcl c (List.mem_append_left _ hc)) vb tb K x
    a hx _ (flipOff_lt hkx), flipOff_flipOff hkx, show (a != (a != b)) = b by cases a <;> cases b <;> rfl, hBK, hyx]

/-- **An input letter as origin of an end comes from the source of the recipe** (Lemma 14.34): along the letters of a
set `S` closed under the strands, whose output letters at the coupons have turn slots, text variables or the input
letters they continue as origins, an end with an input letter as origin reads the input letter of a letter of `S` at
the source, at an offset into its run.
-/
theorem endOrig_inp (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (S : ℕ × ℕ → Prop) :
    ∀ (r : Recipe), r.addresses.Nodup → (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
      WordsOK NT ws ra cutsAt segs P X carries r →
      (∀ c ∈ recipeTriples r, ∀ vb tb, (outOrigins X ws letterCup tabOrig
        (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length) →
      (∀ x y, S x → Expr.Linked ws0 listOne tsrc r x y → S y) →
      (∀ c ∈ recipeTriples r, ∀ x : ℕ × ℕ, x.1 = c.2.2 → S x → ∀ k < letLen ws ra segs x, ∀ vb tb,
        CouponOutOK NT ws ra segs X letterCup tabOrig ws0 listOne tsrc c x k vb tb) →
      ∀ (vb tb : ℕ) (e : (ℕ × ℕ) × Bool) (k j : ℕ), e.1 ∈ Expr.positions ws0 r → S e.1 →
        k < letLen ws ra segs e.1 → endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb e k = .inp j →
        ∃ K y b k', (Expr.srcPos ws0 r)[K]? = some (y, b) ∧ S y ∧ k' < letLen ws ra segs y ∧
          j = runStart ws ra segs (Expr.srcPos ws0 r) K + flipOff b (letLen ws ra segs y) k'
  | .coupon l s t, hnd, hlen, _, _, hS, hocc, vb, tb, ⟨⟨a, i⟩, b⟩, k, j, he, hSe, hk, hj => by
      have hst : s ≠ t := by
        intro h
        subst h
        simp [Expr.addresses] at hnd
      simp only [Expr.positions, Expr.addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, Expr.mem_posWord] at he
      rcases he with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
      · simp only [endOrig, ↓reduceIte, PosSrc.inp.injEq] at hj
        refine ⟨i, (a, i), false, k, ?_, hSe, hk, ?_⟩
        · simp [Expr.srcPos, List.getElem?_map, Expr.getElem?_posWord ws0 hi]
        · simp only [Expr.srcPos]
          rw [← hj, runStart_posWord ws ra segs ws0 (hlen a (by simp [Expr.addresses]))]
          rfl
      · have hts : a ≠ s := fun h => hst h.symm
        simp only [endOrig, hts, ↓reduceIte] at hj
        rcases hocc (l, s, a) (by simp [recipeTriples]) (a, i) rfl hSe k hk vb tb with hv | ⟨i', k', hi', hJ, hk', hv⟩
        · rw [hj] at hv
          simp [PosSrc.IsTV] at hv
        · rw [hj, PosSrc.inp.injEq] at hv
          refine ⟨i', (s, i'), false, k', ?_, hS _ _ hSe (.rel _ _ ⟨false, hJ⟩), hk', ?_⟩
          · simp [Expr.srcPos, List.getElem?_map, Expr.getElem?_posWord ws0 hi']
          · simp only [Expr.srcPos]
            rw [hv, runStart_posWord ws ra segs ws0 (hlen s (by simp [Expr.addresses]))]
            rfl
  | .identity w, _, hlen, _, _, _, _, vb, tb, ⟨⟨a, i⟩, b⟩, k, j, he, hSe, hk, hj => by
      simp only [Expr.positions, Expr.addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Expr.mem_posWord] at he
      obtain ⟨rfl, hi⟩ := he
      simp only [endOrig, PosSrc.inp.injEq] at hj
      refine ⟨i, (a, i), false, k, ?_, hSe, hk, ?_⟩
      · simp [Expr.srcPos, List.getElem?_map, Expr.getElem?_posWord ws0 hi]
      · simp only [Expr.srcPos]
        rw [← hj, runStart_posWord ws ra segs ws0 (hlen a (by simp [Expr.addresses]))]
        rfl
  | .cup _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hj => by
      simp only [endOrig] at hj
      split_ifs at hj
  | .cap w, hnd, hlen, hW, _, _, _, vb, tb, ⟨⟨a, i⟩, b⟩, k, j, he, hSe, hk, hj => by
      simp only [Expr.positions, Expr.addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Expr.mem_posWord] at he
      obtain ⟨rfl, hi⟩ := he
      have hn : ((Expr.posWord ws0 a).map fun x => (x, true)).reverse.length = (ws0.word a).length := by
        simp [Expr.length_posWord]
      obtain ⟨K, hK⟩ : ∃ K, (Expr.srcPos ws0 (.cap a))[K]? = some ((a, i), b) := by
        cases b
        · refine ⟨(ws0.word a).length + i, ?_⟩
          simp only [Expr.srcPos]
          rw [List.getElem?_append_right (by rw [hn]; omega), hn, Nat.add_sub_cancel_left]
          simp [List.getElem?_map, Expr.getElem?_posWord ws0 hi]
        · refine ⟨(ws0.word a).length - 1 - i, ?_⟩
          simp only [Expr.srcPos]
          rw [List.getElem?_append_left (by rw [hn]; omega),
            List.getElem?_reverse (by simp [Expr.length_posWord]; omega)]
          simp [List.getElem?_map, Expr.length_posWord,
            show (ws0.word a).length - 1 - ((ws0.word a).length - 1 - i) = i by omega, Expr.getElem?_posWord ws0 hi]
      rw [endOrig_src NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries hws (.cap a) hnd hlen hW vb tb K (a, i)
        b hK k hk, PosSrc.inp.injEq] at hj
      exact ⟨K, (a, i), b, k, hK, hSe, hk, hj.symm⟩
  | .comp f g, hnd, hlen, hW, hcl, hS, hocc, vb, tb, e, k, j, he, hSe, hk, hj => by
      have hndf := (List.nodup_append.mp hnd).1
      have hndg := (List.nodup_append.mp hnd).2.1
      have hlf := fun c hc => hlen c (List.mem_append_left (Expr.addresses g) hc)
      have hlg := fun c hc => hlen c (List.mem_append_right (Expr.addresses f) hc)
      have hclf := fun c hc => hcl c (List.mem_append_left (recipeTriples g) hc)
      have hclg := fun c hc => hcl c (List.mem_append_right (recipeTriples f) hc)
      have hoccf := fun c hc => hocc c (List.mem_append_left (recipeTriples g) hc)
      have hoccg := fun c hc => hocc c (List.mem_append_right (recipeTriples f) hc)
      have hSf : ∀ x y, S x → Expr.Linked ws0 listOne tsrc f x y → S y := fun x y hx hxy =>
        hS x y hx (Expr.linked_mono ws0 listOne tsrc (r := f) (r' := .comp f g) (fun _ _ _ h => Or.inl h) hxy)
      have hSg : ∀ x y, S x → Expr.Linked ws0 listOne tsrc g x y → S y := fun x y hx hxy =>
        hS x y hx (Expr.linked_mono ws0 listOne tsrc (r := g) (r' := .comp f g) (fun _ _ _ h => Or.inr (Or.inl h)) hxy)
      simp only [Expr.positions, Expr.addresses, List.flatMap_append, List.mem_append] at he
      rcases he with he | he
      · have hx : e.1.1 ∈ f.addresses := by
          obtain ⟨c, hc, hzc⟩ := List.mem_flatMap.mp he
          rw [((Expr.mem_posWord ws0).mp hzc).1]
          exact hc
        simp only [endOrig, hx, ↓reduceIte] at hj
        exact endOrig_inp hws S f hndf hlf hW.1 hclf hSf hoccf vb tb e k j he hSe hk hj
      · have hx : e.1.1 ∉ f.addresses := fun hzf => by
          obtain ⟨c, hc, hzc⟩ := List.mem_flatMap.mp he
          rw [((Expr.mem_posWord ws0).mp hzc).1] at hzf
          exact List.disjoint_of_nodup_append hnd hzf hc
        simp only [endOrig, hx, ↓reduceIte] at hj
        cases hg : endOrig NT ws ra cutsAt segs X letterCup tabOrig g (vb + nVars (recipeC NT ws ra cutsAt f))
            (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) e k with
        | inp j₁ =>
            rw [hg] at hj
            obtain ⟨K, y, b, k', hK, hSy, hk', hj₁⟩ :=
              endOrig_inp hws S g hndg hlg hW.2.1 hclg hSg hoccg _ _ e k j₁ he hSe hk hg
            obtain ⟨x, a, k₂, hxf, hSx, hk₂, hm⟩ :=
              middle_source NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries listOne tsrc hws S hnd hlen hW hcl hS
                hK hSy hk' vb tb
            simp only [PosSrc.through] at hj
            rw [hj₁, hm] at hj
            exact endOrig_inp hws S f hndf hlf hW.1 hclf hSf hoccf vb tb (x, !a) k₂ j hxf hSx hk₂ hj
        | turn _ => rw [hg] at hj; cases hj
        | var _ => rw [hg] at hj; cases hj
        | occOut => rw [hg] at hj; cases hj
  | .tensor f g, hnd, hlen, hW, hcl, hS, hocc, vb, tb, e, k, j, he, hSe, hk, hj => by
      have hndf := (List.nodup_append.mp hnd).1
      have hndg := (List.nodup_append.mp hnd).2.1
      have hlf := fun c hc => hlen c (List.mem_append_left (Expr.addresses g) hc)
      have hlg := fun c hc => hlen c (List.mem_append_right (Expr.addresses f) hc)
      have hclf := fun c hc => hcl c (List.mem_append_left (recipeTriples g) hc)
      have hclg := fun c hc => hcl c (List.mem_append_right (recipeTriples f) hc)
      have hoccf := fun c hc => hocc c (List.mem_append_left (recipeTriples g) hc)
      have hoccg := fun c hc => hocc c (List.mem_append_right (recipeTriples f) hc)
      have hSf : ∀ x y, S x → Expr.Linked ws0 listOne tsrc f x y → S y := fun x y hx hxy =>
        hS x y hx (Expr.linked_mono ws0 listOne tsrc (r := f) (r' := .tensor f g) (fun _ _ _ h => Or.inl h) hxy)
      have hSg : ∀ x y, S x → Expr.Linked ws0 listOne tsrc g x y → S y := fun x y hx hxy =>
        hS x y hx (Expr.linked_mono ws0 listOne tsrc (r := g) (r' := .tensor f g) (fun _ _ _ h => Or.inr h) hxy)
      simp only [Expr.positions, Expr.addresses, List.flatMap_append, List.mem_append] at he
      rcases he with he | he
      · have hx : e.1.1 ∈ f.addresses := by
          obtain ⟨c, hc, hzc⟩ := List.mem_flatMap.mp he
          rw [((Expr.mem_posWord ws0).mp hzc).1]
          exact hc
        simp only [endOrig, hx, ↓reduceIte] at hj
        obtain ⟨K, y, b, k', h1, h2, h3, h4⟩ :=
          endOrig_inp hws S f hndf hlf hW.1 hclf hSf hoccf vb tb e k j he hSe hk hj
        have hKf : K < (Expr.srcPos ws0 f).length := (List.getElem?_eq_some_iff.mp h1).1
        refine ⟨K, y, b, k', ?_, h2, h3, ?_⟩
        · simp only [Expr.srcPos]
          rw [List.getElem?_append_left hKf]
          exact h1
        · simp only [Expr.srcPos]
          rw [runStart_append_left ws ra segs hKf.le]
          exact h4
      · have hx : e.1.1 ∉ f.addresses := fun hzf => by
          obtain ⟨c, hc, hzc⟩ := List.mem_flatMap.mp he
          rw [((Expr.mem_posWord ws0).mp hzc).1] at hzf
          exact List.disjoint_of_nodup_append hnd hzf hc
        simp only [endOrig, hx, ↓reduceIte] at hj
        obtain ⟨j₁, hj₁, rfl⟩ := shiftInp_eq_inp hj
        obtain ⟨K, y, b, k', h1, h2, h3, h4⟩ :=
          endOrig_inp hws S g hndg hlg hW.2 hclg hSg hoccg _ _ e k j₁ he hSe hk hj₁
        refine ⟨(Expr.srcPos ws0 f).length + K, y, b, k', ?_, h2, h3, ?_⟩
        · simp only [Expr.srcPos]
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          exact h1
        · simp only [Expr.srcPos]
          rw [runStart_append_right ws ra segs (by omega), Nat.add_sub_cancel_left, h4,
            inLen_letLen NT ws ra cutsAt segs X ws0 P carries hws f hlf hW.1]
          omega

/-- **The ends of the letters of a set closed under the strands have origins off the outputs of the occurrences**
(for Lemma 14.24), when the output letters of the set at the coupons have turn slots, text variables
or the input letters
they continue as origins. -/
theorem endOrig_ne_occOut (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (S : ℕ × ℕ → Prop) :
    ∀ (r : Recipe), r.addresses.Nodup → (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
      WordsOK NT ws ra cutsAt segs P X carries r →
      (∀ c ∈ recipeTriples r, ∀ vb tb, (outOrigins X ws letterCup tabOrig
        (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length) →
      (∀ x y, S x → Expr.Linked ws0 listOne tsrc r x y → S y) →
      (∀ c ∈ recipeTriples r, ∀ x : ℕ × ℕ, x.1 = c.2.2 → S x → ∀ k < letLen ws ra segs x, ∀ vb tb,
        CouponOutOK NT ws ra segs X letterCup tabOrig ws0 listOne tsrc c x k vb tb) →
      ∀ (vb tb : ℕ) (e : (ℕ × ℕ) × Bool) (k : ℕ), e.1 ∈ Expr.positions ws0 r → S e.1 →
        k < letLen ws ra segs e.1 → endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb e k ≠ .occOut
  | .coupon l s t, hnd, _, _, _, _, hocc, vb, tb, ⟨⟨a, i⟩, b⟩, k, he, hSe, hk => by
      have hst : s ≠ t := by
        intro h
        subst h
        simp [Expr.addresses] at hnd
      simp only [Expr.positions, Expr.addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, Expr.mem_posWord] at he
      rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simp [endOrig]
      · have hts : a ≠ s := fun h => hst h.symm
        simp only [endOrig, hts, ↓reduceIte]
        rcases hocc (l, s, a) (by simp [recipeTriples]) (a, i) rfl hSe k hk vb tb with hv | ⟨_, _, _, _, _, hv⟩
        · exact PosSrc.ne_occOut_of_isTV hv
        · rw [hv]
          simp
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [endOrig]
  | .cup _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [endOrig]
      split_ifs <;> simp
  | .cap _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [endOrig]
      split_ifs <;> simp
  | .comp f g, hnd, hlen, hW, hcl, hS, hocc, vb, tb, e, k, he, hSe, hk => by
      have hndf := (List.nodup_append.mp hnd).1
      have hndg := (List.nodup_append.mp hnd).2.1
      have hlf := fun c hc => hlen c (List.mem_append_left (Expr.addresses g) hc)
      have hlg := fun c hc => hlen c (List.mem_append_right (Expr.addresses f) hc)
      have hclf := fun c hc => hcl c (List.mem_append_left (recipeTriples g) hc)
      have hclg := fun c hc => hcl c (List.mem_append_right (recipeTriples f) hc)
      have hoccf := fun c hc => hocc c (List.mem_append_left (recipeTriples g) hc)
      have hoccg := fun c hc => hocc c (List.mem_append_right (recipeTriples f) hc)
      have hSf : ∀ x y, S x → Expr.Linked ws0 listOne tsrc f x y → S y := fun x y hx hxy =>
        hS x y hx (Expr.linked_mono ws0 listOne tsrc (r := f) (r' := .comp f g) (fun _ _ _ h => Or.inl h) hxy)
      have hSg : ∀ x y, S x → Expr.Linked ws0 listOne tsrc g x y → S y := fun x y hx hxy =>
        hS x y hx (Expr.linked_mono ws0 listOne tsrc (r := g) (r' := .comp f g) (fun _ _ _ h => Or.inr (Or.inl h)) hxy)
      simp only [Expr.positions, Expr.addresses, List.flatMap_append, List.mem_append] at he
      rcases he with he | he
      · have hx : e.1.1 ∈ f.addresses := by
          obtain ⟨c, hc, hzc⟩ := List.mem_flatMap.mp he
          rw [((Expr.mem_posWord ws0).mp hzc).1]
          exact hc
        simp only [endOrig, hx, ↓reduceIte]
        exact endOrig_ne_occOut hws S f hndf hlf hW.1 hclf hSf hoccf vb tb e k he hSe hk
      · have hx : e.1.1 ∉ f.addresses := fun hzf => by
          obtain ⟨c, hc, hzc⟩ := List.mem_flatMap.mp he
          rw [((Expr.mem_posWord ws0).mp hzc).1] at hzf
          exact List.disjoint_of_nodup_append hnd hzf hc
        have hne := endOrig_ne_occOut hws S g hndg hlg hW.2.1 hclg hSg hoccg
          (vb + nVars (recipeC NT ws ra cutsAt f))
            (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) e k he hSe hk
        simp only [endOrig, hx, ↓reduceIte]
        cases hg : endOrig NT ws ra cutsAt segs X letterCup tabOrig g (vb + nVars (recipeC NT ws ra cutsAt f))
            (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) e k with
        | inp j₁ =>
            obtain ⟨K, y, b, k', hK, hSy, hk', hj₁⟩ :=
              endOrig_inp NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries listOne tsrc hws S g hndg hlg hW.2.1
                hclg hSg hoccg _ _ e k j₁ he hSe hk hg
            obtain ⟨x, a, k₂, hxf, hSx, hk₂, hm⟩ :=
              middle_source NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries listOne tsrc hws S hnd hlen hW hcl hS
                hK hSy hk' vb tb
            simp only [PosSrc.through]
            rw [hj₁, hm]
            exact endOrig_ne_occOut hws S f hndf hlf hW.1 hclf hSf hoccf vb tb (x, !a) k₂ hxf hSx hk₂
        | turn _ => simp [PosSrc.through]
        | var _ => simp [PosSrc.through]
        | occOut => exact absurd hg hne
  | .tensor f g, hnd, hlen, hW, hcl, hS, hocc, vb, tb, e, k, he, hSe, hk => by
      have hSf : ∀ x y, S x → Expr.Linked ws0 listOne tsrc f x y → S y := fun x y hx hxy =>
        hS x y hx (Expr.linked_mono ws0 listOne tsrc (r := f) (r' := .tensor f g) (fun _ _ _ h => Or.inl h) hxy)
      have hSg : ∀ x y, S x → Expr.Linked ws0 listOne tsrc g x y → S y := fun x y hx hxy =>
        hS x y hx (Expr.linked_mono ws0 listOne tsrc (r := g) (r' := .tensor f g) (fun _ _ _ h => Or.inr h) hxy)
      simp only [Expr.positions, Expr.addresses, List.flatMap_append, List.mem_append] at he
      rcases he with he | he
      · have hx : e.1.1 ∈ f.addresses := by
          obtain ⟨c, hc, hzc⟩ := List.mem_flatMap.mp he
          rw [((Expr.mem_posWord ws0).mp hzc).1]
          exact hc
        simp only [endOrig, hx, ↓reduceIte]
        exact endOrig_ne_occOut hws S f (List.nodup_append.mp hnd).1
          (fun c hc => hlen c (List.mem_append_left _ hc)) hW.1 (fun c hc => hcl c (List.mem_append_left _ hc)) hSf
          (fun c hc => hocc c (List.mem_append_left _ hc)) vb tb e k he hSe hk
      · have hx : e.1.1 ∉ f.addresses := fun hzf => by
          obtain ⟨c, hc, hzc⟩ := List.mem_flatMap.mp he
          rw [((Expr.mem_posWord ws0).mp hzc).1] at hzf
          exact List.disjoint_of_nodup_append hnd hzf hc
        have hne := endOrig_ne_occOut hws S g (List.nodup_append.mp hnd).2.1
          (fun c hc => hlen c (List.mem_append_right _ hc)) hW.2 (fun c hc => hcl c (List.mem_append_right _ hc)) hSg
          (fun c hc => hocc c (List.mem_append_right _ hc)) (vb + nVars (recipeC NT ws ra cutsAt f))
          (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) e k he hSe hk
        simp only [endOrig, hx, ↓reduceIte]
        cases hg : endOrig NT ws ra cutsAt segs X letterCup tabOrig g (vb + nVars (recipeC NT ws ra cutsAt f))
            (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) e k with
        | occOut => exact absurd hg hne
        | _ => simp [PosSrc.shiftInp]

end Origins

end SymPlGH.Record.Direct
