module

public import SymPlGH.Even.Direct.OwnerMarksCut
public import SymPlGH.Even.Direct.IslandLive

/-!
# The carried variables of an owner with cut circles and fresh tables

Lemmas 14.34 and 14.36. Every variable of a coupon
of list `1` is the reader of a read input or of a fresh output (`varKinds_couponExpr_listOne_some`); the reader of the
`i`-th flagged segment of a word reads the letter of that segment, the `i`-th flagged piece sitting at the same offset
of the word (`freshCarried_kinds`, `passCarried_table_kinds`). In an owner recipe typed by segments, with its circles
cut, every carried position reads a decorated letter of the program at a reader variable (`passCarried_readers`): at an
occurrence the readers of its words, at a table of list `1` the readers of its read segments and of its fresh
segments, one letter each, at a cap the readers of its cuts and the returns of its circles; but the returns, every
carried variable reads the letter of its decorated letter (`passCarriedR_kinds`). The return of a circle shares the
variable of the reader of its cut (`passCarried_var_passCarriedR`). When its occurrences read the empty word
(`OccInputsEmpty`), every carried variable is the reader of an output of an occurrence, of a read input or a fresh
output of a table, or of a cut, and the carried variables but the returns are distinct (`passCarriedR_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The readers of the fresh outputs of a table -/

section Fresh

variable {n : ℕ} {S : CouponSignature n}

/-- Expressions side by side whose variables are all readers have only readers as variables. -/
theorem varKinds_tensorList_some : ∀ (cs : List (CExpr S)) (r : CExpr S),
    (∀ c ∈ cs, ∀ x ∈ CExpr.varKinds c, ∃ b, x = some b) → tensorList cs = some r →
      ∀ x ∈ CExpr.varKinds r, ∃ b, x = some b
  | [], _, _, h => by simp [tensorList] at h
  | [c], r, hc, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hc c List.mem_cons_self
  | c :: c' :: cs, r, hc, h => by
      simp only [tensorList] at h
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      intro x hx
      simp only [CExpr.varKinds, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hc c List.mem_cons_self x hx
      · exact varKinds_tensorList_some (c' :: cs) r' (fun c'' h'' => hc c'' (List.mem_cons_of_mem _ h'')) hr' x hx

/-- The variables of a fresh piece all have defined kinds. -/
theorem varKinds_freshPiece_some (rl : Letter → Fin n) (ws : WordProgram) (b : Bool) (c : ℕ) :
    ∀ x ∈ CExpr.varKinds (freshPiece (S := S) rl ws b c), ∃ b', x = some b' := by
  unfold freshPiece
  cases b <;> simp [CExpr.varKinds]

/-- **Every variable of a coupon of list `1` is a reader**: the reader of a read input or of a fresh output. -/
theorem varKinds_couponExpr_listOne_some {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} (hL : NT.listOne l = true) :
    ∀ x ∈ CExpr.varKinds (couponExpr NT ws l s t), ∃ b, x = some b := by
  have hT : ∀ x ∈ CExpr.varKinds (tableExpr NT ws l s t), ∃ b, x = some b := by
    cases h : freshReadOf NT ws l s t with
    | none =>
        rw [tableExpr_of_none h]
        simp [CExpr.varKinds]
    | some r =>
        rw [tableExpr_of_some h]
        intro x hx
        simp only [CExpr.varKinds, List.nil_append] at hx
        refine varKinds_tensorList_some _ r (fun c hc => ?_) (freshReadOf_some h).2 x hx
        obtain ⟨b, c', rfl⟩ := exists_of_mem_zipWith hc
        exact varKinds_freshPiece_some _ _ b c'
  cases hi : inReadOf NT ws l s t with
  | none =>
      rw [couponExpr_of_noIn hL hi]
      exact hT
  | some ri =>
      rw [couponExpr_of_in hL hi]
      intro x hx
      simp only [CExpr.varKinds, List.mem_append] at hx
      rcases hx with hx | hx
      · refine varKinds_tensorList_some _ ri (fun c hc => ?_) (inReadOf_some hi).2.2 x hx
        obtain ⟨b, c', rfl⟩ := exists_of_mem_zipWith hc
        exact varKinds_freshPiece_some _ _ b c'
      · exact hT x hx

/-- A segment of one letter has a first decorated letter in its orientation. -/
theorem decoWordAt_zero_of_len (P : DecoProgram) {σ : ℕ × Bool × Bool × ℕ} (hl : P.len σ.1 = 1) :
    ∃ t', (decoWordAt P σ.1 σ.2.1)[0]? = some t' := by
  have h0 : 0 < (decoWordAt P σ.1 σ.2.1).length := by
    rw [length_decoWordAt, hl]
    exact Nat.one_pos
  exact ⟨_, List.getElem?_eq_getElem h0⟩

/-- **A reader of a flagged segment of one letter reads a decorated letter**, the first letter of the segment. -/
theorem freshCarried_letter (P : DecoProgram) {base : ℕ} {segsA : List (ℕ × Bool × Bool × ℕ)} {msA : List AccTerm}
    {fresh : ℕ → Bool} (hone : ∀ j σ, segsA[j]? = some σ → fresh j = true → P.len σ.1 = 1) :
    ∀ e ∈ freshCarried P base segsA msA fresh, ∃ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' := by
  intro e he
  rw [freshCarried_eq, List.mem_mapIdx] at he
  obtain ⟨i, hi, rfl⟩ := he
  have hj := List.mem_filter.mp (List.getElem_mem hi)
  have hjs := lt_of_lt_of_le (List.mem_range.mp hj.1) (Nat.min_le_left _ _)
  have h1 := hone _ (segsA.getD _ (0, false, false, 0))
    (by rw [List.getD_eq_getElem _ _ hjs]; exact List.getElem?_eq_getElem hjs) hj.2
  exact decoWordAt_zero_of_len P h1

/-- The reader variables of the fresh segments of a table are distinct. -/
theorem freshCarried_nodup (P : DecoProgram) (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm)
    (fresh : ℕ → Bool) : ((freshCarried P base segsT msT fresh).map fun e => e.2.2).Nodup := by
  have h : (freshCarried P base segsT msT fresh).map (fun e => e.2.2) =
      (List.range (freshCarried P base segsT msT fresh).length).map (base + ·) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [freshCarried]
  rw [h]
  exact List.nodup_range.map fun a b hab => by simpa using hab

/-- The letters read by the readers of the fresh pieces, in order. -/
def freshReaders (rl : Letter → Fin n) (ws : WordProgram) : List Bool → List ℕ → List (Option (Fin n))
  | b :: fl, c :: ps => (if b then [some (rl ((ws.word c).headD (0, false)))] else []) ++ freshReaders rl ws fl ps
  | _, _ => []

/-- **The variables of the readers of the fresh pieces read the letters of the fresh pieces**, in order. -/
theorem varKinds_freshRead_eq (rl : Letter → Fin n) (ws : WordProgram) :
    ∀ (ps : List ℕ) (fl : List Bool) (r : CExpr S), fl.length = ps.length →
      tensorList (List.zipWith (freshPiece rl ws) fl ps) = some r → CExpr.varKinds r = freshReaders rl ws fl ps
  | [], _, _, _, h => by simp [tensorList] at h
  | [_], [], _, hl, _ => by simp at hl
  | [c], [b], r, _, h => by
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, tensorList, Option.some.injEq] at h
      subst h
      cases b <;> simp [freshPiece, freshReaders, CExpr.varKinds]
  | [_], _ :: _ :: _, _, hl, _ => by simp at hl
  | _ :: _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _ :: _, [_], _, hl, _ => by simp at hl
  | c :: c' :: ps, b :: b' :: fl, r, hl, h => by
      simp only [List.zipWith_cons_cons] at h
      unfold tensorList at h
      cases hr' : tensorList (freshPiece rl ws b' c' :: List.zipWith (freshPiece rl ws) fl ps) with
      | none => rw [hr'] at h; simp at h
      | some r' =>
          rw [hr'] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          have ih := varKinds_freshRead_eq rl ws (c' :: ps) (b' :: fl) r' (by simpa using hl)
            (by simp only [List.zipWith_cons_cons]; exact hr')
          rw [show freshReaders rl ws (b :: b' :: fl) (c :: c' :: ps) =
              (if b then [some (rl ((ws.word c).headD (0, false)))] else []) ++
                freshReaders rl ws (b' :: fl) (c' :: ps) from rfl, ← ih]
          cases b <;> simp [freshPiece, CExpr.varKinds]

/-- **The reader at a fresh offset reads the letter of the fresh piece there.** -/
theorem freshReaders_of_offset (rl : Letter → Fin n) (ws : WordProgram) :
    ∀ (ps : List ℕ) (fl : List Bool) (k₀ i k : ℕ), fl.length = ps.length →
      (freshOffsets (ps.map fun c => (ws.word c).length) fl k₀)[i]? = some k →
      ∃ j, j < ps.length ∧ k = k₀ + ((ps.map fun c => (ws.word c).length).take j).sum ∧ fl.getD j false = true ∧
        (freshReaders rl ws fl ps)[i]? = some (some (rl ((ws.word (ps.getD j 0)).headD (0, false))))
  | [], _, _, _, _, _, h => by simp [freshOffsets] at h
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | c :: ps, b :: fl, k₀, i, k, hl, h => by
      simp only [List.map_cons, freshOffsets, List.headD_cons, List.tail_cons] at h
      have hl' : fl.length = ps.length := by simpa using hl
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
        obtain ⟨j, hj, hk, hf, hr⟩ := freshReaders_of_offset rl ws ps fl (k₀ + (ws.word c).length) i k hl' h
        refine ⟨j + 1, by simp; omega, ?_, by simpa using hf, ?_⟩
        · rw [hk, List.map_cons, List.take_succ_cons, List.sum_cons]
          omega
        · simpa [freshReaders] using hr
      · cases i with
        | zero =>
            simp only [↓reduceIte, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            refine ⟨0, by simp, by simp, rfl, ?_⟩
            simp [freshReaders]
        | succ i =>
            simp only [↓reduceIte, List.singleton_append, List.getElem?_cons_succ] at h
            obtain ⟨j, hj, hk, hf, hr⟩ := freshReaders_of_offset rl ws ps fl (k₀ + (ws.word c).length) i k hl' h
            refine ⟨j + 1, by simp; omega, ?_, by simpa using hf, ?_⟩
            · rw [hk, List.map_cons, List.take_succ_cons, List.sum_cons]
              omega
            · simpa [freshReaders] using hr

/-- **The letter at the start of a nonempty word of a concatenation.** -/
theorem getElem?_flatten_sum {α : Type} : ∀ (W : List (List α)) (j : ℕ), j < W.length → W.getD j [] ≠ [] →
    W.flatten[((W.take j).map List.length).sum]? = (W.getD j []).head?
  | [], _, h, _ => absurd h (by simp)
  | w :: W, 0, _, hne => by
      simp only [List.take_zero, List.map_nil, List.sum_nil, List.flatten_cons, List.getD_cons_zero]
      cases w with
      | nil => exact absurd rfl hne
      | cons a w => rfl
  | w :: W, j + 1, h, hne => by
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons, List.getD_cons_succ] at hne ⊢
      rw [List.getElem?_append_right (by omega), show w.length + ((W.take j).map List.length).sum - w.length =
        ((W.take j).map List.length).sum by omega]
      exact getElem?_flatten_sum W j (by simpa using h) hne

end Fresh

/-! ## The carried variables of an owner -/

section Starts

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)

/-- **The occurrences of a recipe read the empty word** (for Lemma 14.24): their inputs are fed by nothing. -/
def OccInputsEmpty (r : Recipe) : Prop :=
  ∀ c ∈ recipeTriples r, NT.listOne c.1 = false → ws.word (ra c.2.1) = []

variable {NT ws ra} in
/-- Empty occurrence inputs of a composite hold for its left factor. -/
theorem occInputsEmpty_comp_left {f g : Recipe} (h : OccInputsEmpty NT ws ra (.comp f g)) : OccInputsEmpty NT ws ra f :=
  fun c hc => h c (List.mem_append_left _ hc)

variable {NT ws ra} in
/-- Empty occurrence inputs of a composite hold for its right factor. -/
theorem occInputsEmpty_comp_right {f g : Recipe} (h : OccInputsEmpty NT ws ra (.comp f g)) :
    OccInputsEmpty NT ws ra g :=
  fun c hc => h c (List.mem_append_right _ hc)

variable {NT ws ra} in
/-- Empty occurrence inputs of a tensor hold for its left factor. -/
theorem occInputsEmpty_tensor_left {f g : Recipe} (h : OccInputsEmpty NT ws ra (.tensor f g)) :
    OccInputsEmpty NT ws ra f :=
  fun c hc => h c (List.mem_append_left _ hc)

variable {NT ws ra} in
/-- Empty occurrence inputs of a tensor hold for its right factor. -/
theorem occInputsEmpty_tensor_right {f g : Recipe} (h : OccInputsEmpty NT ws ra (.tensor f g)) :
    OccInputsEmpty NT ws ra g :=
  fun c hc => h c (List.mem_append_right _ hc)

/-- **Every carried position of a recipe shares its variable with a carried position but a return**: at a cap the
return of a circle carries the variable of the reader of its cut. -/
theorem passCarried_var_passCarriedR : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r offW offV ms,
      ∃ e' ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms, e'.2.2 = e.2.2
  | .coupon _ _ _, _, _, _, e, he => ⟨e, he, rfl⟩
  | .identity _, _, _, _, e, he => by simp [passCarried] at he
  | .cup _, _, _, _, e, he => by simp [passCarried] at he
  | .cap w, offW, offV, ms, e, he => by
      simp only [passCarried, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
      obtain ⟨ci, hci, he⟩ := he
      refine ⟨((ms.drop (segs (ra w)).length).getD ci.1.1 .one,
        (((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1, 0, ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1),
        offV + ci.2), ?_, ?_⟩
      · simp only [passCarriedR, List.mem_map]
        exact ⟨ci, hci, rfl⟩
      · rcases he with rfl | rfl <;> rfl
  | .comp f g, offW, offV, ms, e, he => by
      simp only [passCarried, List.mem_append] at he
      simp only [passCarriedR, List.mem_append]
      rcases he with he | he
      · obtain ⟨e', he', h⟩ := passCarried_var_passCarriedR f offW offV ms e he
        exact ⟨e', Or.inl he', h⟩
      · obtain ⟨e', he', h⟩ := passCarried_var_passCarriedR g _ _ _ e he
        exact ⟨e', Or.inr he', h⟩
  | .tensor f g, offW, offV, ms, e, he => by
      simp only [passCarried, List.mem_append] at he
      simp only [passCarriedR, List.mem_append]
      rcases he with he | he
      · obtain ⟨e', he', h⟩ := passCarried_var_passCarriedR f offW offV _ e he
        exact ⟨e', Or.inl he', h⟩
      · obtain ⟨e', he', h⟩ := passCarried_var_passCarriedR g _ _ _ e he
        exact ⟨e', Or.inr he', h⟩

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (D : DecoReading R)

include hws

omit hws in
/-- **The carried positions of a table of list `1` read decorated letters of the program at reader variables**: the
readers of its read inputs and of its fresh segments, one letter each. -/
theorem passCarried_table_readers {l s t offW offV : ℕ} {ms : List AccTerm} (hL : NT.listOne l = true)
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.coupon l s t))
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK (.coupon l s t) offW offV ms)
    (hl : ms.length = (segs (ra s)).length) :
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P (.coupon l s t) offW offV ms, ∃ t',
      (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧ offV ≤ e.2.2 ∧
        ∃ b, (CExpr.varKinds (recipeC NT ws ra cutsAt (.coupon l s t)))[e.2.2 - offV]? = some (some b) := by
  have hFA := hW.2.2.2 hL
  simp only [AtomsOK, hL, ↓reduceIte] at hA
  have hnv := nVars_couponExpr_listOne hL hFA (offV + inVars NT ws l (ra s) (ra t))
    (cw (offW + inWords NT ws l (ra s) (ra t))) hA.1
  have hiv := inVars_eq_length hFA offV ms hl
  -- every variable of the coupon is a reader
  have hk : ∀ v, offV ≤ v → v < offV + nVars (couponExpr NT ws l (ra s) (ra t)) →
      ∃ b, (CExpr.varKinds (recipeC NT ws ra cutsAt (.coupon l s t)))[v - offV]? = some (some b) := by
    intro v h1 h2
    have hik : v - offV < (CExpr.varKinds (recipeC NT ws ra cutsAt (.coupon l s t))).length := by
      have : nVars (couponExpr NT ws l (ra s) (ra t)) = (CExpr.varKinds (recipeC NT ws ra cutsAt
          (.coupon l s t))).length := rfl
      omega
    obtain ⟨b, hb⟩ := varKinds_couponExpr_listOne_some (NT := NT) (ws := ws) (s := ra s) (t := ra t) hL _
      (List.getElem_mem hik)
    exact ⟨b, by rw [List.getElem?_eq_getElem hik, hb]⟩
  intro e he
  simp only [passCarried, hL, ↓reduceIte, List.mem_append] at he
  rcases he with he | he
  · -- a reader of a read input (Lemma 14.34)
    have hv := inCarried_var e he
    rw [← hiv] at hv
    cases hi : inReadOf NT ws l (ra s) (ra t) with
    | none =>
        rw [inCarried_of_none hi] at he
        exact absurd he List.not_mem_nil
    | some ri =>
        have hsome : (inReadOf NT ws l (ra s) (ra t)).isSome := by rw [hi]; rfl
        have hcarIn : inCarried NT ws P segs l (ra s) (ra t) offV ms =
            freshCarried P offV (segs (ra s)) ms (segInFresh NT segs l (ra s) (ra t)) := by
          simp [inCarried, hi]
        rw [hcarIn] at he
        obtain ⟨t', ht'⟩ := freshCarried_letter P (hFA.inSeg hsome) e he
        exact ⟨t', ht', hv.1, hk _ hv.1 (by rw [hnv]; omega)⟩
  · -- a reader of a fresh output
    have hv := freshCarried_var P (offV + inVars NT ws l (ra s) (ra t)) (segs (ra t))
      (cw (offW + inWords NT ws l (ra s) (ra t))) (segFresh NT segs l (ra s) (ra t)) e he
    obtain ⟨t', ht'⟩ := freshCarried_letter P hFA.seg e he
    exact ⟨t', ht', by omega, hk _ (by omega) (by rw [hnv]; omega)⟩

/-- **The readers of the flagged segments of a word read the letters of their decorated letters** (Lemma 14.34): when
the flagged pieces and the flagged segments of the word at `a` are one letter each and lie at the same offsets of the
word, the reader of the `i`-th flagged piece reads the letter of the `i`-th flagged segment. -/
theorem freshCarried_kinds (hlo : D.lo = X.letterOf) (hNT : ∀ a, NT.readLetter a = X.letterOf a) {a base : ℕ}
    {pf sf : List Bool} {msA : List AccTerm} {r : CExpr R.signature}
    (hsegA : segDecoWord P (segs a) = P.word a) (hms : msA.length = (segs a).length)
    (hpl : pf.length = (spinePieces ws a).length)
    (hpiece : ∀ j c, (spinePieces ws a)[j]? = some c → pf.getD j false = true → (ws.word c).length = 1)
    (hseg : ∀ j σ, (segs a)[j]? = some σ → sf.getD j false = true → P.len σ.1 = 1)
    (hoff : freshOffsets ((spinePieces ws a).map fun c => (ws.word c).length) pf 0 =
      freshOffsets ((segs a).map fun σ => P.len σ.1) sf 0)
    (hr : tensorList (List.zipWith (freshPiece NT.readLetter ws) pf (spinePieces ws a)) = some r) :
    ∀ e ∈ freshCarried P base (segs a) msA (fun j => sf.getD j false), ∃ i t', e.2.2 = base + i ∧
      (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧ (CExpr.varKinds r)[i]? = some (some (D.lo t'.1)) := by
  intro e he
  rw [freshCarried_eq, hms, Nat.min_self, List.mem_mapIdx] at he
  obtain ⟨i, hi, rfl⟩ := he
  -- the flagged segment `j` of the entry
  set fl := (List.range (segs a).length).filter (fun j => sf.getD j false) with hfl
  have hj := List.mem_filter.mp (List.getElem_mem hi)
  have hjs := List.mem_range.mp hj.1
  have hfresh : sf.getD fl[i] false = true := hj.2
  have hone := hseg fl[i] ((segs a).getD fl[i] (0, false, false, 0))
    (by rw [List.getD_eq_getElem _ _ hjs]; exact List.getElem?_eq_getElem hjs) hfresh
  obtain ⟨t', ht'⟩ := decoWordAt_zero_of_len P hone
  refine ⟨i, t', rfl, ht', ?_⟩
  -- the offset of the segment in the word, the `i`-th flagged offset
  set segLens := (segs a).map fun σ => P.len σ.1 with hsegLens
  have hoffS : (freshOffsets segLens sf 0)[i]? = some (0 + (segLens.take fl[i]).sum) := by
    rw [freshOffsets_eq_range, List.getElem?_map, hsegLens, List.length_map]
    rw [show ((List.range (segs a).length).filter fun j => sf.getD j false) = fl from rfl,
      List.getElem?_eq_getElem hi]
    rfl
  rw [← hoff] at hoffS
  obtain ⟨jp, hjp, hk, hflag, hrd⟩ := freshReaders_of_offset NT.readLetter ws (spinePieces ws a) pf 0 i _ hpl hoffS
  -- the letter at that offset, read through the pieces and through the segments
  have hpc : (ws.word ((spinePieces ws a).getD jp 0)).length = 1 :=
    hpiece jp _ (by rw [List.getD_eq_getElem _ _ hjp]; exact List.getElem?_eq_getElem hjp) hflag
  have hP : (ws.word a)[(segLens.take fl[i]).sum]? = (ws.word ((spinePieces ws a).getD jp 0)).head? := by
    have e1 := getElem?_flatten_sum ((spinePieces ws a).map ws.word) jp (by simpa using hjp)
      (by
        rw [List.getD_eq_getElem _ _ (by simpa using hjp), List.getElem_map, ← List.getD_eq_getElem _ 0 hjp]
        intro h
        rw [h] at hpc
        exact absurd hpc (by simp))
    rw [← flatMap_spinePieces ws a, List.flatMap_def, show (segLens.take fl[i]).sum =
      (((spinePieces ws a).map ws.word).take jp |>.map List.length).sum by
        rw [List.map_take, List.map_map]; simpa [Function.comp_def] using hk, e1,
      List.getD_eq_getElem _ _ (by simpa using hjp), List.getElem_map, ← List.getD_eq_getElem _ 0 hjp]
  have hS : (ws.word a)[(segLens.take fl[i]).sum]? = some t'.1 := by
    have e2 := getElem?_flatten_sum ((segs a).map fun σ => decoWordAt P σ.1 σ.2.1) fl[i] (by simpa using hjs)
      (by
        rw [List.getD_eq_getElem _ _ (by simpa using hjs), List.getElem_map, ← List.getD_eq_getElem _
          (0, false, false, 0) hjs]
        intro h
        rw [h] at ht'
        simp at ht')
    have e3 : (((segs a).map fun σ => decoWordAt P σ.1 σ.2.1).take fl[i] |>.map List.length) =
        segLens.take fl[i] := by
      rw [hsegLens, List.map_take, List.map_map]
      congr 1
      apply List.map_congr_left
      intro σ _
      simp [length_decoWordAt]
    rw [e3] at e2
    have e4 : (P.word a)[(segLens.take fl[i]).sum]? = some t' := by
      rw [← hsegA]
      unfold segDecoWord
      rw [e2, List.getD_eq_getElem _ _ (by simpa using hjs), List.getElem_map, ← List.getD_eq_getElem _
        (0, false, false, 0) hjs]
      rw [List.head?_eq_getElem?]
      exact ht'
    rw [← hws, List.getElem?_map, e4]
    rfl
  have hlet : (ws.word ((spinePieces ws a).getD jp 0)).headD (0, false) = t'.1 := by
    rw [hP] at hS
    cases hw : ws.word ((spinePieces ws a).getD jp 0) with
    | nil => rw [hw] at hS; simp at hS
    | cons x w => rw [hw] at hS; simpa using hS
  rw [varKinds_freshRead_eq NT.readLetter ws _ _ r hpl hr, hrd, hlet, hNT, hlo]

/-- **The readers of a table of list `1` read the letters of their decorated letters** (Lemma 14.34): the `i`-th read
segment of the source and the `i`-th read piece sit at one offset of the source word, and the `i`-th fresh segment and
the `i`-th fresh piece of the target at one offset of the target word, so the reader of the piece reads the letter of
the segment. -/
theorem passCarried_table_kinds (hlo : D.lo = X.letterOf) (hNT : ∀ a, NT.readLetter a = X.letterOf a)
    {l s t offW offV : ℕ} {ms : List AccTerm} (hL : NT.listOne l = true)
    (hW : WordsOK NT ws ra cutsAt segs P X carries (.coupon l s t))
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK (.coupon l s t) offW offV ms)
    (hl : ms.length = (segs (ra s)).length) :
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P (.coupon l s t) offW offV ms, ∃ t',
      (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧ offV ≤ e.2.2 ∧
        (CExpr.varKinds (recipeC NT ws ra cutsAt (.coupon l s t)))[e.2.2 - offV]? = some (some (D.lo t'.1)) := by
  have hFA := hW.2.2.2 hL
  have hsegS : segDecoWord P (segs (ra s)) = P.word (ra s) := hW.1
  have hsegT : segDecoWord P (segs (ra t)) = P.word (ra t) := hW.2.1
  simp only [AtomsOK, hL, ↓reduceIte] at hA
  have hcw := hA.1
  have hnvT := nVars_tableExpr hFA (offV + inVars NT ws l (ra s) (ra t)) (cw (offW + inWords NT ws l (ra s) (ra t)))
    hcw
  have hiv := inVars_eq_length hFA offV ms hl
  -- the table and the readers of its fresh outputs
  have hT : ∀ e ∈ freshCarried P (offV + inVars NT ws l (ra s) (ra t)) (segs (ra t))
      (cw (offW + inWords NT ws l (ra s) (ra t))) (segFresh NT segs l (ra s) (ra t)), ∃ i t',
      e.2.2 = offV + inVars NT ws l (ra s) (ra t) + i ∧ (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
        (CExpr.varKinds (tableExpr NT ws l (ra s) (ra t)))[i]? = some (some (D.lo t'.1)) := by
    intro e he
    cases hfr : freshReadOf NT ws l (ra s) (ra t) with
    | none =>
        have h0 : nVars (tableExpr NT ws l (ra s) (ra t)) = 0 := by
          rw [tableExpr_of_none hfr]
          simp [nVars, CExpr.varKinds]
        rw [h0] at hnvT
        rw [List.eq_nil_of_length_eq_zero hnvT.symm] at he
        exact absurd he List.not_mem_nil
    | some r =>
        obtain ⟨i, t', hie, ht', hk⟩ := freshCarried_kinds NT ws segs P X hws D hlo hNT hsegT hcw hFA.flags hFA.piece
          hFA.seg hFA.offsets (freshReadOf_some hfr).2 e he
        refine ⟨i, t', hie, ht', ?_⟩
        rw [tableExpr_of_some hfr]
        simp only [CExpr.varKinds, List.nil_append]
        exact hk
  intro e he
  simp only [passCarried, hL, ↓reduceIte, List.mem_append] at he
  rcases he with he | he
  · -- a reader of a read input (Lemma 14.34)
    cases hi : inReadOf NT ws l (ra s) (ra t) with
    | none =>
        rw [inCarried_of_none hi] at he
        exact absurd he List.not_mem_nil
    | some ri =>
        have hsome : (inReadOf NT ws l (ra s) (ra t)).isSome := by rw [hi]; rfl
        have hcarIn : inCarried NT ws P segs l (ra s) (ra t) offV ms =
            freshCarried P offV (segs (ra s)) ms (segInFresh NT segs l (ra s) (ra t)) := by
          simp [inCarried, hi]
        rw [hcarIn] at he
        have hpl : (pieceInFlags NT ws l (ra s) (ra t)).length = (spinePieces ws (ra s)).length := by
          simp [pieceInFlags]
        obtain ⟨i, t', hie, ht', hk⟩ := freshCarried_kinds NT ws segs P X hws D hlo hNT hsegS hl hpl
          (hFA.inPiece hsome) (hFA.inSeg hsome) (hFA.inOffsets hsome) (inReadOf_some hi).2.2 e he
        refine ⟨t', ht', by omega, ?_⟩
        rw [hie, Nat.add_sub_cancel_left]
        show (CExpr.varKinds (couponExpr NT ws l (ra s) (ra t)))[i]? = _
        rw [couponExpr_of_in hL hi]
        simp only [CExpr.varKinds]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]
        exact hk
  · -- a reader of a fresh output
    obtain ⟨i, t', hie, ht', hk⟩ := hT e he
    refine ⟨t', ht', by omega, ?_⟩
    show (CExpr.varKinds (couponExpr NT ws l (ra s) (ra t)))[e.2.2 - offV]? = _
    cases hi : inReadOf NT ws l (ra s) (ra t) with
    | none =>
        rw [couponExpr_of_noIn hL hi, hie, inVars_of_none hi, Nat.add_zero, Nat.add_sub_cancel_left]
        exact hk
    | some ri =>
        have hri : (CExpr.varKinds ri).length = inVars NT ws l (ra s) (ra t) := by simp [inVars, hi, nVars]
        rw [couponExpr_of_in hL hi]
        simp only [CExpr.varKinds]
        rw [hie, show offV + inVars NT ws l (ra s) (ra t) + i - offV = (CExpr.varKinds ri).length + i by omega,
          List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hk

/-- **The carried positions of a recipe typed by segments read decorated letters of the program at reader
variables** (Section 12): the readers of the words of its occurrences, of the fresh segments of its
tables, of its cuts, and the returns of its circles. -/
theorem passCarried_readers (hlo : D.lo = X.letterOf) :
    ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    WordsOK NT ws ra cutsAt segs P X carries r →
    AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms →
    ms.length = (r.segSrc segs ra).length →
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r offW offV ms, ∃ t',
      (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧ offV ≤ e.2.2 ∧
        ∃ b, (CExpr.varKinds (recipeC NT ws ra cutsAt r))[e.2.2 - offV]? = some (some b)
  | .coupon l s t, offW, offV, ms, hW, hA, hl, e, he => by
      simp only [Expr.segSrc] at hl
      cases hL : NT.listOne l
      · obtain ⟨hs, ht, hocc, -⟩ := hW
        obtain ⟨k, hk, hin, hout, -, hdec⟩ := hocc hL
        simp only [AtomsOK, hL, Bool.false_eq_true, ↓reduceIte] at hA
        cases hd : decoderLeg NT ws l (ra t) k with
        | none =>
            simp only [passCarried, hL, hk, hd, Bool.false_eq_true, ↓reduceIte] at he
            have hc : recipeC NT ws ra cutsAt (.coupon l s t) = occExpr k := by
              simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
            rw [hc]
            obtain ⟨t', ht', hb, hk'⟩ := occ_carried_kinds P D X ws hlo hws k offV _ _ ms (cv offV) (ra s) (ra t) hs
              ht hin hout hl.symm hA.symm e he
            exact ⟨t', ht', hb, _, hk'⟩
        | some r =>
            simp only [passCarried, hL, hk, hd, Bool.false_eq_true, ↓reduceIte] at he
            obtain ⟨sz, sl, hsegs, hsl⟩ := hdec r hd
            have hc : recipeC NT ws ra cutsAt (.coupon l s t) = decoderExpr k r := by
              simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
            rw [hc]
            rw [hsegs, List.dropLast_concat] at he
            obtain ⟨t', ht', hb, hk'⟩ := decoder_carried_kinds ws P X D hlo hws k r offV _ sz sl ms (cv offV) (ra s)
              (ra t) hs (by rw [← hsegs]; exact ht) hsl hin hout hl.symm (by rw [hA, hsegs]; simp) e he
            exact ⟨t', ht', hb, _, hk'⟩
      · exact passCarried_table_readers NT ws ra cutsAt segs P X carries cw cv tabV rail TableOK hL hW hA hl e he
  | .identity _, _, _, _, _, _, _, e, he => by simp [passCarried] at he
  | .cup _, _, _, _, _, _, _, e, he => by simp [passCarried] at he
  | .cap w, offW, offV, ms, hW, hA, hl, e, he => by
      simp only [passCarried, List.mem_flatMap] at he
      obtain ⟨ci, hci, he⟩ := he
      have hcw : (cutsAt w)[ci.2]? = some ci.1 := List.mem_zipIdx_iff_getElem?.mp hci
      obtain ⟨-, -, hone, -, hlen1⟩ := hW.2 ci.1 (List.mem_of_getElem? hcw)
      have hlen : P.len ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1 = 1 := by
        rw [← length_decoWordAt P _ ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1, ← hlen1, ← hone]
        simp [segDecoWord]
      have hk : ∃ b, (CExpr.varKinds (recipeC NT ws ra cutsAt (.cap w)))[offV + ci.2 - offV]? = some (some b) := by
        show ∃ b, (CExpr.varKinds (cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd)))[offV + ci.2 -
          offV]? = some (some b)
        rw [varKinds_cutCap, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_map, hcw]
        exact ⟨_, rfl⟩
      have hin : ∀ b' : Bool, ∃ t', (decoWordAt P ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1 b')[0]? =
          some t' := by
        intro b'
        have h0 : 0 < (decoWordAt P ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1 b').length := by
          rw [length_decoWordAt, hlen]
          exact Nat.one_pos
        exact ⟨_, List.getElem?_eq_getElem h0⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · obtain ⟨t', ht'⟩ := hin ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1
        exact ⟨t', ht', Nat.le_add_right _ _, hk⟩
      · obtain ⟨t', ht'⟩ := hin (!((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1)
        exact ⟨t', ht', Nat.le_add_right _ _, hk⟩
  | .comp f g, offW, offV, ms, hW, hA, hl, e, he => by
      have hK : CExpr.varKinds (recipeC NT ws ra cutsAt (.comp f g)) =
          CExpr.varKinds (recipeC NT ws ra cutsAt f) ++ CExpr.varKinds (recipeC NT ws ra cutsAt g) := rfl
      have hlg : (memOut NT ws ra cutsAt segs cw cv f offW offV ms).length = (g.segSrc segs ra).length := by
        rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW offV ms hW.1 hA.1 hl,
          length_eq_of_key hW.2.2]
      simp only [passCarried, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨t', ht', hb, b, hk⟩ := passCarried_readers hlo f offW offV ms hW.1 hA.1 hl e he
        have hlt := (passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW offV
          ms hW.1 hA.1 hl e he).2
        refine ⟨t', ht', hb, b, ?_⟩
        rw [hK, List.getElem?_append_left (by simp only [nVars] at hlt; omega)]
        exact hk
      · obtain ⟨t', ht', hb, b, hk⟩ := passCarried_readers hlo g _ _ _ hW.2.1 hA.2 hlg e he
        refine ⟨t', ht', by omega, b, ?_⟩
        rw [hK, List.getElem?_append_right (by simp only [nVars] at hb ⊢; omega)]
        rw [show e.2.2 - offV - (CExpr.varKinds (recipeC NT ws ra cutsAt f)).length =
          e.2.2 - (offV + nVars (recipeC NT ws ra cutsAt f)) by simp only [nVars]; omega]
        exact hk
  | .tensor f g, offW, offV, ms, hW, hA, hl, e, he => by
      have hK : CExpr.varKinds (recipeC NT ws ra cutsAt (.tensor f g)) =
          CExpr.varKinds (recipeC NT ws ra cutsAt f) ++ CExpr.varKinds (recipeC NT ws ra cutsAt g) := rfl
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      have hlf : (armIn NT ws ra cutsAt segs f g offV ms).length = (f.segSrc segs ra).length := by
        simp [armIn]; omega
      simp only [passCarried, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨t', ht', hb, b, hk⟩ := passCarried_readers hlo f offW offV _ hW.1 hA.1 hlf e he
        have hlt := (passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW offV
          _ hW.1 hA.1 hlf e he).2
        refine ⟨t', ht', hb, b, ?_⟩
        rw [hK, List.getElem?_append_left (by simp only [nVars] at hlt; omega)]
        exact hk
      · obtain ⟨t', ht', hb, b, hk⟩ := passCarried_readers hlo g _ _ _ hW.2 hA.2 (by simp; omega) e he
        refine ⟨t', ht', by omega, b, ?_⟩
        rw [hK, List.getElem?_append_right (by simp only [nVars] at hb ⊢; omega)]
        rw [show e.2.2 - offV - (CExpr.varKinds (recipeC NT ws ra cutsAt f)).length =
          e.2.2 - (offV + nVars (recipeC NT ws ra cutsAt f)) by simp only [nVars]; omega]
        exact hk

/-- **The carried variables of a recipe typed by segments, but the returns of its circles, read the letters of their
decorated letters** (Section 12): the readers of the words of its occurrences, of the fresh segments of
its tables, and of its cuts, whose letter is the one letter of the segment of the cut. -/
theorem passCarriedR_kinds (hlo : D.lo = X.letterOf) (hNT : ∀ a, NT.readLetter a = X.letterOf a) :
    ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    WordsOK NT ws ra cutsAt segs P X carries r →
    AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms →
    ms.length = (r.segSrc segs ra).length →
    ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms, ∃ t',
      (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧ offV ≤ e.2.2 ∧
        (CExpr.varKinds (recipeC NT ws ra cutsAt r))[e.2.2 - offV]? = some (some (D.lo t'.1))
  | .coupon l s t, offW, offV, ms, hW, hA, hl, e, he => by
      simp only [Expr.segSrc] at hl
      simp only [passCarriedR] at he
      cases hL : NT.listOne l
      · obtain ⟨hs, ht, hocc, -⟩ := hW
        obtain ⟨k, hk, hin, hout, -, hdec⟩ := hocc hL
        simp only [AtomsOK, hL, Bool.false_eq_true, ↓reduceIte] at hA
        cases hd : decoderLeg NT ws l (ra t) k with
        | none =>
            simp only [passCarried, hL, hk, hd, Bool.false_eq_true, ↓reduceIte] at he
            have hc : recipeC NT ws ra cutsAt (.coupon l s t) = occExpr k := by
              simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
            rw [hc]
            exact occ_carried_kinds P D X ws hlo hws k offV _ _ ms (cv offV) (ra s) (ra t) hs ht hin hout hl.symm
              hA.symm e he
        | some r =>
            simp only [passCarried, hL, hk, hd, Bool.false_eq_true, ↓reduceIte] at he
            obtain ⟨sz, sl, hsegs, hsl⟩ := hdec r hd
            have hc : recipeC NT ws ra cutsAt (.coupon l s t) = decoderExpr k r := by
              simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
            rw [hc]
            rw [hsegs, List.dropLast_concat] at he
            exact decoder_carried_kinds ws P X D hlo hws k r offV _ sz sl ms (cv offV) (ra s) (ra t) hs
              (by rw [← hsegs]; exact ht) hsl hin hout hl.symm (by rw [hA, hsegs]; simp) e he
      · exact passCarried_table_kinds NT ws ra cutsAt segs P X carries cw cv tabV rail TableOK hws D hlo hNT hL hW hA
          hl e he
  | .identity _, _, _, _, _, _, _, e, he => by simp [passCarriedR] at he
  | .cup _, _, _, _, _, _, _, e, he => by simp [passCarriedR] at he
  | .cap w, offW, offV, ms, hW, hA, hl, e, he => by
      simp only [passCarriedR, List.mem_map] at he
      obtain ⟨ci, hci, rfl⟩ := he
      have hcw : (cutsAt w)[ci.2]? = some ci.1 := List.mem_zipIdx_iff_getElem?.mp hci
      obtain ⟨-, -, hone, -, hlen1⟩ := hW.2 ci.1 (List.mem_of_getElem? hcw)
      obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hlen1
      have hdw : decoWordAt P ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1
          ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1 = [u] := by
        rw [← hu, ← hone]
        simp [segDecoWord]
      have hwu : ws.word ci.1.2.2.1 = [u.1] := by rw [← hws, hu]; rfl
      refine ⟨u, ?_, Nat.le_add_right _ _, ?_⟩
      · show (decoWordAt P ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1
          ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1)[0]? = some u
        rw [hdw]
        rfl
      · show (CExpr.varKinds (cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd)))[offV + ci.2 - offV]? = _
        rw [varKinds_cutCap, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_map, hcw]
        simp [readLetterAt, portWordAt, hwu, hNT, hlo]
  | .comp f g, offW, offV, ms, hW, hA, hl, e, he => by
      have hK : CExpr.varKinds (recipeC NT ws ra cutsAt (.comp f g)) =
          CExpr.varKinds (recipeC NT ws ra cutsAt f) ++ CExpr.varKinds (recipeC NT ws ra cutsAt g) := rfl
      have hlg : (memOut NT ws ra cutsAt segs cw cv f offW offV ms).length = (g.segSrc segs ra).length := by
        rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW offV ms hW.1 hA.1 hl,
          length_eq_of_key hW.2.2]
      simp only [passCarriedR, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨t', ht', hb, hk⟩ := passCarriedR_kinds hlo hNT f offW offV ms hW.1 hA.1 hl e he
        have hlt := (passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW offV
          ms hW.1 hA.1 hl e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW offV ms e he)).2
        refine ⟨t', ht', hb, ?_⟩
        rw [hK, List.getElem?_append_left (by simp only [nVars] at hlt; omega)]
        exact hk
      · obtain ⟨t', ht', hb, hk⟩ := passCarriedR_kinds hlo hNT g _ _ _ hW.2.1 hA.2 hlg e he
        refine ⟨t', ht', by omega, ?_⟩
        rw [hK, List.getElem?_append_right (by simp only [nVars] at hb ⊢; omega)]
        rw [show e.2.2 - offV - (CExpr.varKinds (recipeC NT ws ra cutsAt f)).length =
          e.2.2 - (offV + nVars (recipeC NT ws ra cutsAt f)) by simp only [nVars]; omega]
        exact hk
  | .tensor f g, offW, offV, ms, hW, hA, hl, e, he => by
      have hK : CExpr.varKinds (recipeC NT ws ra cutsAt (.tensor f g)) =
          CExpr.varKinds (recipeC NT ws ra cutsAt f) ++ CExpr.varKinds (recipeC NT ws ra cutsAt g) := rfl
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      have hlf : (armIn NT ws ra cutsAt segs f g offV ms).length = (f.segSrc segs ra).length := by
        simp [armIn]; omega
      simp only [passCarriedR, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨t', ht', hb, hk⟩ := passCarriedR_kinds hlo hNT f offW offV _ hW.1 hA.1 hlf e he
        have hlt := (passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW offV
          _ hW.1 hA.1 hlf e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW offV _ e he)).2
        refine ⟨t', ht', hb, ?_⟩
        rw [hK, List.getElem?_append_left (by simp only [nVars] at hlt; omega)]
        exact hk
      · obtain ⟨t', ht', hb, hk⟩ := passCarriedR_kinds hlo hNT g _ _ _ hW.2 hA.2 (by simp; omega) e he
        refine ⟨t', ht', by omega, ?_⟩
        rw [hK, List.getElem?_append_right (by simp only [nVars] at hb ⊢; omega)]
        rw [show e.2.2 - offV - (CExpr.varKinds (recipeC NT ws ra cutsAt f)).length =
          e.2.2 - (offV + nVars (recipeC NT ws ra cutsAt f)) by simp only [nVars]; omega]
        exact hk

omit D in
/-- **The carried variables of a recipe whose occurrences read the empty word, but the returns of its circles, are
distinct.** -/
theorem passCarriedR_nodup : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    OccInputsEmpty NT ws ra r → WordsOK NT ws ra cutsAt segs P X carries r →
    AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms →
    ms.length = (r.segSrc segs ra).length →
    ((passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms).map fun e => e.2.2).Nodup
  | .coupon l s t, offW, offV, ms, hR, hW, _, hl => by
      simp only [Expr.segSrc] at hl
      show ((passCarried NT ws ra (fun _ => []) segs cw cv P (.coupon l s t) offW offV ms).map fun e => e.2.2).Nodup
      cases hL : NT.listOne l
      · obtain ⟨hs, -, hocc, -⟩ := hW
        obtain ⟨k, hk, hin, -⟩ := hocc hL
        rw [passCarried_coupon_emptyIn NT ws ra segs P X cw cv hws hL hk hs
          (hR (l, s, t) (by simp [recipeTriples]) hL) hin hl]
        exact carriedAt_nodup P _ _ _
      · -- the readers of the read inputs, then those of the fresh outputs
        simp only [passCarried, hL, ↓reduceIte, List.map_append]
        have hiv := inVars_eq_length (hW.2.2.2 hL) offV ms hl
        refine List.nodup_append.mpr ⟨?_, freshCarried_nodup P _ _ _ _, ?_⟩
        · unfold inCarried
          cases inReadOf NT ws l (ra s) (ra t) with
          | none => simp
          | some _ => exact freshCarried_nodup P _ _ _ _
        · intro a ha b hb hab
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
          have h1 := (inCarried_var e he).2
          have h2 := (freshCarried_var P _ _ _ _ e' he').1
          rw [← hiv] at h1
          omega
  | .identity _, _, _, _, _, _, _, _ => by simp [passCarriedR]
  | .cup _, _, _, _, _, _, _, _ => by simp [passCarriedR]
  | .cap w, offW, offV, ms, _, _, _, _ => by
      have h : (passCarriedR NT ws ra cutsAt segs cw cv P (.cap w) offW offV ms).map (fun e => e.2.2) =
          ((cutsAt w).zipIdx.map Prod.snd).map (offV + ·) := by
        simp only [passCarriedR, List.map_map]
        apply List.map_congr_left
        intro ci _
        rfl
      rw [h, List.zipIdx_map_snd]
      exact (List.nodup_range').map fun a b h => by simpa using h
  | .comp f g, offW, offV, ms, hR, hW, hA, hl => by
      have hlg : (memOut NT ws ra cutsAt segs cw cv f offW offV ms).length = (g.segSrc segs ra).length := by
        rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW offV ms hW.1 hA.1 hl,
          length_eq_of_key hW.2.2]
      simp only [passCarriedR, List.map_append]
      refine List.nodup_append.mpr ⟨passCarriedR_nodup f offW offV ms (occInputsEmpty_comp_left hR) hW.1
        hA.1 hl, passCarriedR_nodup g _ _ _ (occInputsEmpty_comp_right hR) hW.2.1 hA.2 hlg, ?_⟩
      intro a ha b hb hab
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
      have h1 := (passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW offV ms
        hW.1 hA.1 hl e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW offV ms e he)).2
      have h2 := (passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2.1
        hA.2 hlg e' (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e' he')).1
      omega
  | .tensor f g, offW, offV, ms, hR, hW, hA, hl => by
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      have hlf : (armIn NT ws ra cutsAt segs f g offV ms).length = (f.segSrc segs ra).length := by
        simp [armIn]; omega
      have hlg : (ms.drop (f.segSrc segs ra).length).length = (g.segSrc segs ra).length := by simp; omega
      simp only [passCarriedR, List.map_append]
      refine List.nodup_append.mpr ⟨passCarriedR_nodup f offW offV _ (occInputsEmpty_tensor_left hR) hW.1
        hA.1 hlf, passCarriedR_nodup g _ _ _ (occInputsEmpty_tensor_right hR) hW.2 hA.2 hlg, ?_⟩
      intro a ha b hb hab
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
      have h1 := (passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW offV _
        hW.1 hA.1 hlf e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW offV _ e he)).2
      have h2 := (passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2
        hA.2 hlg e' (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e' he')).1
      omega

end Starts

end SymPlGH.Record.Direct
