module

public import SymPlGH.Even.Direct.NodeRunFlow
public import SymPlGH.Even.Direct.RouteCore.RouteCoreKinds

/-!
# The starts of the strands at the outputs of the tables

Lemma 14.34 (a strand ends either at a leg of a bounded coupon that
is no continuation or at a current argument of a transport; each strand has a chosen start, at an end or at a
cut of a circle, carrying a variable x_tau; each segment either references a ribbon interval, forwards or in
reversed dual order, or starts a fresh letter).

When the output of a table of list `1` starts a strand on a letter of a reader line (the new current `N′` of a
transport, whose two current arguments are bounded ends with positions of their own, Lemmas 14.34 and 14.37;
the current `N` of a chart), the compressed expression follows it by the reader of that letter, a variable of
the text (`freshReadOf`, on the pieces of the spine of the target word). On the stored segments of
the target the same outputs
are the fresh segments (`segFresh`), each of one letter, and the variables of their readers carry the positions of
the decorated letters of these segments (`freshCarried`). The two lists agree when the fresh pieces and the fresh
segments lie at the same offsets of the target word (`FreshAligned`).

* `freshOffsets`: the offsets of the flagged entries of a list of lengths;
* `freshRead_flow`: the readers of the fresh pieces pass the carried positions exactly when every reader variable
  holds the position at the offset of its piece;
* `oracleFitsW_freshLayer`, `oracleTurnsW_freshLayer`: the word nodes of the readers are identities, with empty
  oracle values and no turn slots;
* `freshAligned_route`: over the flags of the route (`routeFreshFlags`: the first output of a transport and of a chart,
  on a letter of a reader line), the fresh outputs are aligned when the target of such a table starts with a piece of
  one letter and with a segment of one letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Offsets of flagged entries -/

/-- **The offsets of the flagged entries of a list of lengths**, counted from `k`: for every flagged entry, `k` plus
the sum of the lengths before it. -/
def freshOffsets : List ℕ → List Bool → ℕ → List ℕ
  | [], _, _ => []
  | n :: ns, fl, k => (if fl.headD false then [k] else []) ++ freshOffsets ns fl.tail (k + n)

/-- The fresh offsets from a shifted start are the shifted offsets. -/
theorem freshOffsets_shift : ∀ (ns : List ℕ) (fl : List Bool) (k m : ℕ),
    freshOffsets ns fl (k + m) = (freshOffsets ns fl k).map (· + m)
  | [], _, _, _ => rfl
  | n :: ns, fl, k, m => by
      simp only [freshOffsets, List.map_append]
      rw [show k + m + n = (k + n) + m by omega, freshOffsets_shift ns fl.tail (k + n) m]
      split_ifs <;> simp

/-- The fresh offsets of a list headed by `n` start with zero when flagged and shift the rest by
`n`. -/
theorem freshOffsets_cons (n : ℕ) (ns : List ℕ) (b : Bool) (fl : List Bool) :
    freshOffsets (n :: ns) (b :: fl) 0 = (if b then [0] else []) ++ (freshOffsets ns fl 0).map (· + n) := by
  show (if b then [0] else []) ++ freshOffsets ns fl (0 + n) = _
  rw [freshOffsets_shift]

/-- The number of fresh offsets of a list headed by `n` counts its flag. -/
theorem length_freshOffsets_cons (n : ℕ) (ns : List ℕ) (b : Bool) (fl : List Bool) :
    (freshOffsets (n :: ns) (b :: fl) 0).length = (if b then 1 else 0) + (freshOffsets ns fl 0).length := by
  rw [freshOffsets_cons, List.length_append, List.length_map]
  cases b <;> rfl

/-- There are no fresh offsets without flags. -/
theorem freshOffsets_eq_nil : ∀ (ns : List ℕ) (fl : List Bool) (k : ℕ),
    (∀ j < ns.length, fl.getD j false = false) → freshOffsets ns fl k = []
  | [], _, _, _ => rfl
  | n :: ns, fl, k, h => by
      have h0 : fl.headD false = false := by
        have := h 0 (by simp)
        cases fl <;> simp_all
      simp only [freshOffsets, h0, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      refine freshOffsets_eq_nil ns fl.tail (k + n) fun j hj => ?_
      have := h (j + 1) (by simp; omega)
      cases fl <;> simp_all

/-! ## The fresh segments of a table and their readers -/

section Segments

variable {n : ℕ} {S : CouponSignature n}

/-- **The flags of the output segments of a table** of list `1`: the node tables at the numbers of the segments of
its source and its target. -/
def segFlags (NT : NodeTables S) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (l s t : ℕ) : List Bool :=
  NT.freshFlags l (segs s).length (segs t).length

/-- **The output segment `j` of a table starts a strand read by a variable of the text.** -/
def segFresh (NT : NodeTables S) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (l s t j : ℕ) : Bool :=
  (segFlags NT segs l s t).getD j false

/-- **The flags of the source segments of a table** of list `1`: one per segment of its source, from the node tables at
the numbers of the segments of its source and its target. -/
def segInFlags (NT : NodeTables S) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (l s t : ℕ) : List Bool :=
  (List.range (segs s).length).map fun j => (NT.inFlags l (segs s).length (segs t).length).getD j false

/-- **The source segment `j` of a table is read at its input** (for Lemma 14.24). -/
def segInFresh (NT : NodeTables S) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (l s t j : ℕ) : Bool :=
  (segInFlags NT segs l s t).getD j false

/-- **The carried positions of the readers of the fresh segments of a table** (for Lemma 14.24): one entry per fresh
segment of the target, in order, with the member of its creator, its decorated letter (the first letter of the
segment, in the orientation of the segment) and its reader variable counted from `base`. -/
def freshCarried (_P : DecoProgram) (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm)
    (fresh : ℕ → Bool) : List (AccTerm × (ℕ × ℕ × Bool) × ℕ) :=
  (((segsT.zip msT).zipIdx).filter fun p => fresh p.2).mapIdx fun i p => (p.1.2, (p.1.1.1, 0, p.1.1.2.1), base + i)

/-- **The fresh outputs of a table are read at their segments** (for Lemma 14.24): the flags are one per piece of
the spine of the target, every fresh piece and every fresh segment is one letter, and the fresh pieces and the fresh
segments lie at the same offsets of the target word; at a table reading its inputs, the same of the read pieces and the
read segments of its source (Lemma 14.34). -/
structure FreshAligned (NT : NodeTables S) (ws : WordProgram) (P : DecoProgram)
    (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (l s t : ℕ) : Prop where
  flags : (pieceFlags NT ws l s t).length = (spinePieces ws t).length
  piece : ∀ j c, (spinePieces ws t)[j]? = some c → (pieceFlags NT ws l s t).getD j false = true →
    (ws.word c).length = 1
  seg : ∀ j σ, (segs t)[j]? = some σ → segFresh NT segs l s t j = true → P.len σ.1 = 1
  offsets : freshOffsets ((spinePieces ws t).map fun c => (ws.word c).length) (pieceFlags NT ws l s t) 0 =
    freshOffsets ((segs t).map fun σ => P.len σ.1) (segFlags NT segs l s t) 0
  inPiece : (inReadOf NT ws l s t).isSome → ∀ j c, (spinePieces ws s)[j]? = some c →
    (pieceInFlags NT ws l s t).getD j false = true → (ws.word c).length = 1
  inSeg : (inReadOf NT ws l s t).isSome → ∀ j σ, (segs s)[j]? = some σ → segInFresh NT segs l s t j = true →
    P.len σ.1 = 1
  inOffsets : (inReadOf NT ws l s t).isSome →
    freshOffsets ((spinePieces ws s).map fun c => (ws.word c).length) (pieceInFlags NT ws l s t) 0 =
      freshOffsets ((segs s).map fun σ => P.len σ.1) (segInFlags NT segs l s t) 0

/-- A table expression has at least one word. -/
theorem one_le_wordCount_tableExpr {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} :
    1 ≤ wordCount (tableExpr NT ws l s t) := by
  unfold tableExpr
  cases freshReadOf NT ws l s t <;> simp [wordCount]

end Segments

/-! ## The offsets and the readers of the fresh segments -/

section Lists

/-- The fresh offsets are the flagged positions of the range, shifted. -/
theorem freshOffsets_eq_range : ∀ (ns : List ℕ) (fl : List Bool) (k : ℕ),
    freshOffsets ns fl k = ((List.range ns.length).filter fun j => fl.getD j false).map fun j => k + (ns.take j).sum
  | [], _, _ => rfl
  | n :: ns, fl, k => by
      have hp : ((fun j => fl.getD j false) ∘ Nat.succ) = fun j => fl.tail.getD j false := by
        funext j; cases fl <;> simp
      have hg : ((fun j => k + ((n :: ns).take j).sum) ∘ Nat.succ) = fun j => k + n + (ns.take j).sum := by
        funext j; simp [Nat.add_assoc]
      have h0 : fl.getD 0 false = fl.headD false := by cases fl <;> rfl
      rw [freshOffsets, freshOffsets_eq_range ns fl.tail (k + n), List.length_cons, List.range_succ_eq_map,
        List.filter_cons, List.filter_map, hp, h0]
      cases hb : fl.headD false
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.map_map, hg]
      · simp only [↓reduceIte, List.map_cons, List.map_map, hg, List.take_zero, List.sum_nil, Nat.add_zero,
          List.singleton_append]

/-- Filtering an indexed zip is filtering the range. -/
theorem zipIdx_filter_eq {α β : Type} (f : ℕ → Bool) (da : α) (db : β) :
    ∀ (as : List α) (bs : List β) (j₀ : ℕ),
      ((as.zip bs).zipIdx j₀).filter (fun p => f p.2) =
        ((List.range (min as.length bs.length)).filter fun j => f (j₀ + j)).map
          fun j => ((as.getD j da, bs.getD j db), j₀ + j)
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: as, b :: bs, j₀ => by
      have hp : ((fun j => f (j₀ + j)) ∘ Nat.succ) = fun j => f (j₀ + 1 + j) := by
        funext j; simp only [Function.comp_apply]; congr 1; omega
      have hg : ((fun j => (((a :: as).getD j da, (b :: bs).getD j db), j₀ + j)) ∘ Nat.succ) =
          fun j => ((as.getD j da, bs.getD j db), j₀ + 1 + j) := by
        funext j; simp only [Function.comp_apply, Nat.succ_eq_add_one, List.getD_cons_succ]; congr 1; omega
      rw [List.zip_cons_cons, List.zipIdx_cons, List.filter_cons, zipIdx_filter_eq f da db as bs (j₀ + 1),
        List.length_cons, List.length_cons, Nat.add_min_add_right, List.range_succ_eq_map, List.filter_cons,
        List.filter_map, hp]
      cases hf : f j₀
      · simp only [Bool.false_eq_true, ↓reduceIte, List.map_map, hg]
      · simp only [Nat.add_zero, ↓reduceIte, List.map_cons, List.map_map, hg, List.getD_cons_zero]

/-- An indexed map after a map is an indexed map of the composite. -/
theorem mapIdx_map_left {α β γ : Type*} (f : α → β) (g : ℕ → β → γ) (l : List α) :
    (l.map f).mapIdx g = l.mapIdx fun i a => g i (f a) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

/-- **The entries of the readers of the fresh segments**: the `i`-th entry reads the `i`-th fresh segment. -/
theorem freshCarried_eq (P : DecoProgram) (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm)
    (fresh : ℕ → Bool) :
    freshCarried P base segsT msT fresh =
      ((List.range (min segsT.length msT.length)).filter fresh).mapIdx fun i j =>
        (msT.getD j .one, ((segsT.getD j (0, false, false, 0)).1, 0, (segsT.getD j (0, false, false, 0)).2.1),
          base + i) := by
  rw [freshCarried, zipIdx_filter_eq fresh (0, false, false, 0) .one segsT msT 0, mapIdx_map_left]
  simp

/-- There is one fresh offset per flagged position. -/
theorem length_freshOffsets (ns : List ℕ) (fl : List Bool) (k : ℕ) :
    (freshOffsets ns fl k).length = ((List.range ns.length).filter fun j => fl.getD j false).length := by
  rw [freshOffsets_eq_range, List.length_map]

/-- There is one fresh carried entry per flagged position. -/
theorem length_freshCarried (P : DecoProgram) (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm)
    (fresh : ℕ → Bool) :
    (freshCarried P base segsT msT fresh).length =
      ((List.range (min segsT.length msT.length)).filter fresh).length := by
  rw [freshCarried_eq, List.length_mapIdx]

/-- **The reader variables of the fresh segments are consecutive from `base`.** -/
theorem freshCarried_var (P : DecoProgram) (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm)
    (fresh : ℕ → Bool) : ∀ e ∈ freshCarried P base segsT msT fresh,
      base ≤ e.2.2 ∧ e.2.2 < base + (freshCarried P base segsT msT fresh).length := by
  intro e he
  unfold freshCarried at he ⊢
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp he
  rw [List.length_mapIdx]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi base⟩

end Lists

section Counts

variable {n : ℕ} {S : CouponSignature n}

/-- A fresh piece has one variable when flagged and none otherwise. -/
theorem nVars_freshPiece (rl : Letter → Fin n) (ws : WordProgram) (b : Bool) (c : ℕ) :
    nVars (freshPiece (S := S) rl ws b c) = if b then 1 else 0 := by
  unfold freshPiece
  cases b <;> simp [nVars, CExpr.varKinds]

/-- A tensor of a nonempty list exists. -/
theorem tensorList_ne_none : ∀ (cs : List (CExpr S)), cs ≠ [] → tensorList cs ≠ none
  | [], h => absurd rfl h
  | [_], _ => by simp [tensorList]
  | c :: c' :: cs, _ => by
      simp only [tensorList, ne_eq, Option.map_eq_none_iff]
      exact tensorList_ne_none (c' :: cs) (List.cons_ne_nil _ _)

/-- **The readers of the fresh pieces have one variable per fresh piece.** -/
theorem nVars_freshRead (rl : Letter → Fin n) (ws : WordProgram) :
    ∀ (fl : List Bool) (ps : List ℕ) (r : CExpr S), fl.length = ps.length →
      tensorList (List.zipWith (freshPiece rl ws) fl ps) = some r →
      nVars r = (freshOffsets (ps.map fun c => (ws.word c).length) fl 0).length
  | [], [], _, _, h => by simp [tensorList] at h
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | [b], [c], r, _, h => by
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, tensorList, Option.some.injEq] at h
      subst h
      rw [nVars_freshPiece]
      cases b <;> simp [freshOffsets]
  | [_], _ :: _ :: _, _, hl, _ => by simp at hl
  | _ :: _ :: _, [_], _, hl, _ => by simp at hl
  | b :: b' :: fl, c :: c' :: ps, r, hl, h => by
      simp only [List.zipWith_cons_cons] at h
      unfold tensorList at h
      cases hr' : tensorList (freshPiece rl ws b' c' :: List.zipWith (freshPiece rl ws) fl ps) with
      | none => rw [hr'] at h; simp at h
      | some r' =>
          rw [hr'] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          have ih := nVars_freshRead rl ws (b' :: fl) (c' :: ps) r' (by simpa using hl)
            (by simp only [List.zipWith_cons_cons]; exact hr')
          have ht : nVars (CExpr.tensor (freshPiece (S := S) rl ws b c) r') =
              nVars (freshPiece (S := S) rl ws b c) + nVars r' := by
            simp [nVars, CExpr.varKinds]
          rw [ht, nVars_freshPiece, show (c :: c' :: ps).map (fun c => (ws.word c).length) =
              (ws.word c).length :: (c' :: ps).map (fun c => (ws.word c).length) from rfl,
            length_freshOffsets_cons, ih]

/-- The input length of the tensor of the fresh pieces is the total length of the words at their
    addresses. -/
theorem inLen_freshPieces (rl : Letter → Fin n) (ws : WordProgram) :
    ∀ (fl : List Bool) (ps : List ℕ) (r : CExpr S), fl.length = ps.length →
      tensorList (List.zipWith (freshPiece rl ws) fl ps) = some r → inLen ws r = (ps.flatMap ws.word).length
  | [], [], _, _, h => by simp [tensorList] at h
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | [b], [c], r, _, h => by
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, tensorList, Option.some.injEq] at h
      subst h
      cases b <;> simp [freshPiece, inLen, portWordAt]
  | [_], _ :: _ :: _, _, hl, _ => by simp at hl
  | _ :: _ :: _, [_], _, hl, _ => by simp at hl
  | b :: b' :: fl, c :: c' :: ps, r, hl, h => by
      simp only [List.zipWith_cons_cons] at h
      unfold tensorList at h
      cases hr' : tensorList (freshPiece rl ws b' c' :: List.zipWith (freshPiece rl ws) fl ps) with
      | none => rw [hr'] at h; simp at h
      | some r' =>
          rw [hr'] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          have ih := inLen_freshPieces rl ws (b' :: fl) (c' :: ps) r' (by simpa using hl)
            (by simp only [List.zipWith_cons_cons]; exact hr')
          have hp : inLen ws (freshPiece (S := S) rl ws b c) = (ws.word c).length := by
            cases b <;> simp [freshPiece, inLen, portWordAt]
          simp only [inLen, hp, ih, List.flatMap_cons, List.length_append]

/-- A coupon of list `1` reads the word of its source. -/
theorem inLen_couponExpr_listOne {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} (hL : NT.listOne l = true) :
    inLen ws (couponExpr NT ws l s t) = (ws.word s).length := by
  cases hi : inReadOf NT ws l s t with
  | none =>
      rw [couponExpr_of_noIn hL hi]
      unfold tableExpr
      cases freshReadOf NT ws l s t <;> simp [inLen, portWordAt]
  | some ri =>
      rw [couponExpr_of_in hL hi]
      simp only [inLen]
      have hlen : (pieceInFlags NT ws l s t).length = (spinePieces ws s).length := by simp [pieceInFlags]
      rw [inLen_freshPieces NT.readLetter ws _ _ ri hlen (inReadOf_some hi).2.2, flatMap_spinePieces]

/-- **A table of list `1` with the readers of its fresh outputs has one variable per fresh output**: as many as the
readers of its fresh segments. -/
theorem nVars_tableExpr {NT : NodeTables S} {ws : WordProgram} {P : DecoProgram}
    {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {l s t : ℕ}
    (hA : FreshAligned NT ws P segs l s t) (base : ℕ) (msT : List AccTerm) (hms : msT.length = (segs t).length) :
    nVars (tableExpr NT ws l s t) = (freshCarried P base (segs t) msT (segFresh NT segs l s t)).length := by
  rw [length_freshCarried, hms, Nat.min_self]
  have hseg : ((List.range (segs t).length).filter (segFresh NT segs l s t)).length =
      (freshOffsets ((segs t).map fun σ => P.len σ.1) (segFlags NT segs l s t) 0).length := by
    rw [length_freshOffsets, List.length_map]
    rfl
  rw [hseg, ← hA.offsets]
  cases h : freshReadOf NT ws l s t with
  | none =>
      rw [tableExpr_of_none h, length_freshOffsets, List.length_map]
      simp only [nVars, CExpr.varKinds, List.length_nil]
      unfold freshReadOf at h
      by_cases hany : (pieceFlags NT ws l s t).any id = true
      · simp only [hany, ↓reduceIte] at h
        have hz : List.zipWith (freshPiece (S := S) NT.readLetter ws) (pieceFlags NT ws l s t) (spinePieces ws t) =
            [] := by
          by_contra hne
          exact tensorList_ne_none _ hne h
        have hps : spinePieces ws t = [] := by
          have := congrArg List.length hz
          simp only [List.length_zipWith, List.length_nil] at this
          rw [hA.flags, Nat.min_self] at this
          exact List.length_eq_zero_iff.mp this
        simp [hps]
      · symm
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro j _
        simp only [List.any_eq_true, id_eq, not_exists, not_and] at hany
        rw [List.getD_eq_getElem?_getD]
        cases hj : (pieceFlags NT ws l s t)[j]? with
        | none => simp
        | some b => simpa using hany b (List.mem_of_getElem? hj)
  | some r =>
      rw [tableExpr_of_some h]
      have h' := (freshReadOf_some h).2
      have hv : nVars (CExpr.comp (CExpr.table (S := S) l (s, false) (t, false)) r) = nVars r := by
        simp [nVars, CExpr.varKinds]
      rw [hv, nVars_freshRead NT.readLetter ws _ _ r hA.flags h']

/-- The variables of the readers of the read inputs of a table of list `1`. -/
def inVars (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) : ℕ :=
  match inReadOf NT ws l s t with
  | some ri => nVars ri
  | none => 0

/-- The word nodes of the readers of the read inputs of a table of list `1`. -/
def inWords (NT : NodeTables S) (ws : WordProgram) (l s t : ℕ) : ℕ :=
  match inReadOf NT ws l s t with
  | some ri => wordCount ri
  | none => 0

/-- **The carried positions of the readers of the read inputs of a table** (for Lemma 14.24): at a
table reading its inputs,
one entry per read segment of its source, in order, with the member arriving on it, its decorated letter and its reader
variable counted from `base`. -/
def inCarried (NT : NodeTables S) (ws : WordProgram) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
    (l s t base : ℕ) (msS : List AccTerm) : List (AccTerm × (ℕ × ℕ × Bool) × ℕ) :=
  match inReadOf NT ws l s t with
  | some _ => freshCarried P base (segs s) msS (segInFresh NT segs l s t)
  | none => []

/-- Without an input read there are no input variables. -/
theorem inVars_of_none {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} (h : inReadOf NT ws l s t = none) :
    inVars NT ws l s t = 0 := by
  simp [inVars, h]

/-- Without an input read there are no input words. -/
theorem inWords_of_none {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} (h : inReadOf NT ws l s t = none) :
    inWords NT ws l s t = 0 := by
  simp [inWords, h]

/-- Without an input read there are no input carried entries. -/
theorem inCarried_of_none {NT : NodeTables S} {ws : WordProgram} {P : DecoProgram}
    {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {l s t base : ℕ} {msS : List AccTerm} (h : inReadOf NT ws l s t = none) :
    inCarried NT ws P segs l s t base msS = [] := by
  simp [inCarried, h]

/-- **The readers of the read inputs of a table read the variables counted from their base.** -/
theorem inCarried_var {NT : NodeTables S} {ws : WordProgram} {P : DecoProgram}
    {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {l s t base : ℕ} {msS : List AccTerm} :
    ∀ e ∈ inCarried NT ws P segs l s t base msS,
      base ≤ e.2.2 ∧ e.2.2 < base + (inCarried NT ws P segs l s t base msS).length := by
  intro e he
  unfold inCarried at he ⊢
  cases hi : inReadOf NT ws l s t with
  | none => simp [hi] at he
  | some _ =>
      simp only [hi] at he ⊢
      exact freshCarried_var P base (segs s) msS _ e he

/-- **A coupon of list `1` has one variable per read input and per fresh output**: the readers of its read inputs,
then as many as the readers of its fresh segments. -/
theorem nVars_couponExpr_listOne {NT : NodeTables S} {ws : WordProgram} {P : DecoProgram}
    {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {l s t : ℕ} (hL : NT.listOne l = true)
    (hA : FreshAligned NT ws P segs l s t) (base : ℕ) (msT : List AccTerm) (hms : msT.length = (segs t).length) :
    nVars (couponExpr NT ws l s t) = inVars NT ws l s t +
      (freshCarried P base (segs t) msT (segFresh NT segs l s t)).length := by
  rw [← nVars_tableExpr hA base msT hms]
  cases hi : inReadOf NT ws l s t with
  | none => rw [couponExpr_of_noIn hL hi, inVars_of_none hi, Nat.zero_add]
  | some ri =>
      rw [couponExpr_of_in hL hi]
      simp [inVars, hi, nVars, CExpr.varKinds]

/-- **A coupon of list `1` has the word nodes of the readers of its read inputs, then those of its table.** -/
theorem wordCount_couponExpr_listOne {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} (hL : NT.listOne l = true) :
    wordCount (couponExpr NT ws l s t) = inWords NT ws l s t + wordCount (tableExpr NT ws l s t) := by
  cases hi : inReadOf NT ws l s t with
  | none => rw [couponExpr_of_noIn hL hi, inWords_of_none hi, Nat.zero_add]
  | some ri =>
      rw [couponExpr_of_in hL hi]
      simp [inWords, hi, wordCount]

/-- **The readers of the read inputs of a table are as many as the read segments of its source**, when they are
aligned. -/
theorem inVars_eq_length {NT : NodeTables S} {ws : WordProgram} {P : DecoProgram}
    {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {l s t : ℕ} (hA : FreshAligned NT ws P segs l s t) (base : ℕ)
    (msS : List AccTerm) (hms : msS.length = (segs s).length) :
    inVars NT ws l s t = (inCarried NT ws P segs l s t base msS).length := by
  cases hi : inReadOf NT ws l s t with
  | none => rw [inVars_of_none hi, inCarried_of_none hi]; rfl
  | some ri =>
      simp only [inVars, inCarried, hi]
      rw [length_freshCarried, hms, Nat.min_self]
      have hpl : (pieceInFlags NT ws l s t).length = (spinePieces ws s).length := by simp [pieceInFlags]
      rw [nVars_freshRead NT.readLetter ws _ _ ri hpl (inReadOf_some hi).2.2, hA.inOffsets (by rw [hi]; rfl),
        length_freshOffsets, List.length_map]
      rfl

end Counts

section SegPositions

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram) (D : DecoReading R)

end SegPositions

/-! ## The readers of the fresh pieces -/

section Readers

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The shape of the readers of fresh pieces**: identities, identities followed by a reader, side by side. -/
inductive IsFreshLayer : CExpr R.signature → Prop
  | id (q : ℕ × Bool) : IsFreshLayer (.identity q)
  | read (q : ℕ × Bool) (a : Fin R.letters) : IsFreshLayer (.comp (.identity q) (.read a))
  | tensor {f g : CExpr R.signature} : IsFreshLayer f → IsFreshLayer g → IsFreshLayer (.tensor f g)

/-- A fresh piece is a fresh layer. -/
theorem isFreshLayer_freshPiece (rl : Letter → Fin R.letters) (ws : WordProgram) (b : Bool) (c : ℕ) :
    IsFreshLayer (freshPiece (S := R.signature) rl ws b c) := by
  unfold freshPiece
  cases b
  · exact .id _
  · exact .read _ _

/-- A tensor of fresh layers is a fresh layer. -/
theorem isFreshLayer_tensorList : ∀ (cs : List (CExpr R.signature)) (r : CExpr R.signature),
    (∀ c ∈ cs, IsFreshLayer c) → tensorList cs = some r → IsFreshLayer r
  | [], _, _, h => by simp [tensorList] at h
  | [c], r, hc, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      exact hc c (by simp)
  | c :: c' :: cs, r, hc, h => by
      simp only [tensorList] at h
      cases hr : tensorList (c' :: cs) with
      | none => rw [hr] at h; simp at h
      | some r' =>
          rw [hr] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          exact .tensor (hc c (by simp)) (isFreshLayer_tensorList (c' :: cs) r'
            (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hr)

/-- A member of a zip with a function is the function at some pair. -/
theorem exists_of_mem_zipWith {α β γ : Type*} {f : α → β → γ} :
    ∀ {l₁ : List α} {l₂ : List β} {x : γ}, x ∈ List.zipWith f l₁ l₂ → ∃ a b, x = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: _, b :: _, _, h => by
      rw [List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨a, b, rfl⟩
      · exact exists_of_mem_zipWith h

/-- A fresh read is a fresh layer. -/
theorem isFreshLayer_freshReadOf {NT : NodeTables R.signature} {ws : WordProgram} {l s t : ℕ} {r : CExpr R.signature}
    (h : freshReadOf NT ws l s t = some r) : IsFreshLayer r := by
  refine isFreshLayer_tensorList _ r (fun c hc => ?_) (freshReadOf_some h).2
  obtain ⟨b, p, rfl⟩ := exists_of_mem_zipWith hc
  exact isFreshLayer_freshPiece _ _ _ _

/-- An input read is a fresh layer. -/
theorem isFreshLayer_inReadOf {NT : NodeTables R.signature} {ws : WordProgram} {l s t : ℕ} {ri : CExpr R.signature}
    (h : inReadOf NT ws l s t = some ri) : IsFreshLayer ri := by
  refine isFreshLayer_tensorList _ ri (fun c hc => ?_) (inReadOf_some h).2.2
  obtain ⟨b, p, rfl⟩ := exists_of_mem_zipWith hc
  exact isFreshLayer_freshPiece _ _ _ _

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- A fresh layer has no turns. -/
theorem nTurns_freshLayer {r : CExpr R.signature} (h : IsFreshLayer r) : nTurns X ws letterCup r = 0 := by
  induction h with
  | id q => rfl
  | read q a => simp [nTurns, wordCoords, turnCoords]
  | tensor _ _ ihf ihg =>
      simp only [nTurns] at ihf ihg ⊢
      simp [wordCoords, ihf, ihg]

variable (hr : ∀ a, R.readerCount a ≤ d) (P : DecoProgram) (D : DecoReading R)

end Readers

/-! ## The flow through the readers of the fresh pieces -/

section Flow

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)

/-- The input length of a fresh piece is the length of its word. -/
theorem inLen_freshPiece (rl : Letter → Fin R.letters) (b : Bool) (c : ℕ) :
    inLen ws (freshPiece (S := R.signature) rl ws b c) = (ws.word c).length := by
  unfold freshPiece
  cases b <;> simp [inLen, portWordAt]

end Flow

/-! ## The fresh outputs over the flags of the route -/

section Route

variable {n : ℕ} {S : CouponSignature n}

/-- **The first output of a table starts a strand read by a variable of the text** (Lemmas 14.34, 14.36 and 14.37): the
table is a transport or a chart, and its first output has no source. -/
def headFresh (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool) (l : ℕ) : Bool :=
  (tableSrcAt transportLabel coreOf l 0 1 0).isNone && lineOut transportLabel chartL l 0

/-- Whether the first output of a table has a source depends on its label alone, when there is a first output. -/
theorem tableSrcAt_zero_isNone (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (l ns nt : ℕ) (hnt : 0 < nt) :
    (tableSrcAt transportLabel coreOf l ns nt 0).isNone = (tableSrcAt transportLabel coreOf l 0 1 0).isNone := by
  by_cases hl : l = transportLabel
  · simp [tableSrcAt, hl]
  · rcases hk : coreOf l with _ | k
    · simp [tableSrcAt, hl, hk]
    · cases k with
      | cl _ _ => simp [tableSrcAt, hl, hk]
      | cu _ => simp [tableSrcAt, hl, hk]
      | dp _ => simp [tableSrcAt, hl, hk, dpSrc]
      | sl _ =>
          simp only [tableSrcAt, hl, hk, ↓reduceIte, slLetterSrc]
          split_ifs <;> first | rfl | omega
      | dl _ => simp [tableSrcAt, hl, hk]

/-- **The flags of the route are those of the first output.** -/
theorem routeFreshFlags_eq (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool) (l ns nt : ℕ) :
    routeFreshFlags transportLabel coreOf chartL l ns nt =
      (List.range nt).map fun j => decide (j = 0) && headFresh transportLabel coreOf chartL l := by
  unfold routeFreshFlags headFresh
  refine List.map_congr_left fun j hj' => ?_
  by_cases hj : j = 0
  · subst hj
    rw [tableSrcAt_zero_isNone _ _ _ _ _ (List.mem_range.mp hj')]
    simp
  · simp [lineOut, hj]

/-- The fresh flag of the route at an index `j` is set exactly when `j = 0`, `j < nt`, and the head
    is fresh. -/
theorem getD_routeFreshFlags (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool) (l ns nt j : ℕ) :
    (routeFreshFlags transportLabel coreOf chartL l ns nt).getD j false =
      (decide (j = 0) && decide (j < nt) && headFresh transportLabel coreOf chartL l) := by
  rw [routeFreshFlags_eq, List.getD_eq_getElem?_getD]
  by_cases hj : j < nt
  · simp [hj]
  · have hnone : ((List.range nt).map fun j => decide (j = 0) && headFresh transportLabel coreOf chartL l)[j]? =
        none := List.getElem?_eq_none (by simp; omega)
    rw [hnone]
    simp [hj]

/-- With the flags set only at the head, according to `b`, the fresh offsets are `[k]` when `b`
    holds and empty otherwise. -/
theorem freshOffsets_head (m : ℕ) (ns : List ℕ) (b : Bool) (k : ℕ) :
    freshOffsets (m :: ns) ((List.range (ns.length + 1)).map fun j => decide (j = 0) && b) k =
      if b then [k] else [] := by
  rw [freshOffsets, freshOffsets_eq_nil]
  · simp [List.range_succ_eq_map]
  · intro j hj
    rw [List.getD_eq_getElem?_getD, List.range_succ_eq_map]
    simp [List.getElem?_range hj]


/-- **Flagged at its last entry alone**, a nonempty list of lengths has one offset, the sum of the lengths before its
last entry. -/
theorem freshOffsets_lastFlag (ns : List ℕ) (hne : ns ≠ []) (fl : List Bool)
    (hfl : ∀ j < ns.length, fl.getD j false = decide (j + 1 = ns.length)) (k : ℕ) :
    freshOffsets ns fl k = [k + ns.dropLast.sum] := by
  rw [freshOffsets_eq_range]
  obtain ⟨m, hm⟩ : ∃ m, ns.length = m + 1 := ⟨ns.length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩
  have hfilt : (List.range ns.length).filter (fun j => fl.getD j false) = [m] := by
    rw [hm, List.range_succ, List.filter_append]
    have h1 : (List.range m).filter (fun j => fl.getD j false) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      have hj' := List.mem_range.mp hj
      rw [hfl j (by omega)]
      simp only [decide_eq_true_eq]
      omega
    have h2 : [m].filter (fun j => fl.getD j false) = [m] := by
      have hm' : fl.getD m false = true := by
        rw [hfl m (by omega), hm]
        simp
      simp only [List.filter, hm']
    rw [h1, h2, List.nil_append]
  rw [hfilt, List.map_singleton, List.dropLast_eq_take, hm, Nat.add_sub_cancel]

/-- The flags of the route at an input of `ns` pieces or segments: the last one. -/
theorem getD_routeInFlags (transportLabel l ns nt j : ℕ) (hl : l = transportLabel) (hj : j < ns) :
    (routeInFlags transportLabel l ns nt).getD j false = decide (j + 1 = ns) := by
  subst hl
  simp [routeInFlags, List.getD_eq_getElem?_getD, List.getElem?_range hj]

/-- **The read inputs of a table of the route are aligned** (Lemma 14.34): over the flags of the route, when a transport
has a source ending with a piece of one letter, its segments one per letter of the source. -/
theorem inAligned_route {NT : NodeTables S} {transportLabel : ℕ} (hIn : NT.inFlags = routeInFlags transportLabel)
    {ws : WordProgram} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {l s t : ℕ}
    (lasts : l = transportLabel →
      (∃ init c, spinePieces ws s = init ++ [c] ∧ (ws.word c).length = 1) ∧
        (∀ σ ∈ segs s, P.len σ.1 = 1) ∧ (segs s).length = (ws.word s).length) :
    ((inReadOf NT ws l s t).isSome → ∀ j c, (spinePieces ws s)[j]? = some c →
      (pieceInFlags NT ws l s t).getD j false = true → (ws.word c).length = 1) ∧
    ((inReadOf NT ws l s t).isSome → ∀ j σ, (segs s)[j]? = some σ → segInFresh NT segs l s t j = true →
      P.len σ.1 = 1) ∧
    ((inReadOf NT ws l s t).isSome →
      freshOffsets ((spinePieces ws s).map fun c => (ws.word c).length) (pieceInFlags NT ws l s t) 0 =
        freshOffsets ((segs s).map fun σ => P.len σ.1) (segInFlags NT segs l s t) 0) := by
  by_cases hl : l = transportLabel
  · obtain ⟨⟨init, c₀, hsp, hc₀⟩, hseg, hn⟩ := lasts hl
    have hpf : ∀ j, j < (spinePieces ws s).length →
        (pieceInFlags NT ws l s t).getD j false = decide (j + 1 = (spinePieces ws s).length) := by
      intro j hj
      rw [pieceInFlags, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
        Option.getD_some, hIn, getD_routeInFlags _ _ _ _ _ hl hj]
    have hsf : ∀ j, j < (segs s).length →
        (segInFlags NT segs l s t).getD j false = decide (j + 1 = (segs s).length) := by
      intro j hj
      rw [segInFlags, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
        Option.getD_some, hIn, getD_routeInFlags _ _ _ _ _ hl hj]
    refine ⟨fun _ j c hj hf => ?_, fun _ j σ hj _ => hseg σ (List.mem_of_getElem? hj), fun _ => ?_⟩
    · have hjl : j < (spinePieces ws s).length := (List.getElem?_eq_some_iff.mp hj).1
      rw [hpf j hjl, decide_eq_true_eq, hsp, List.length_append, List.length_singleton] at hf
      rw [hsp, show j = init.length by omega, List.getElem?_concat_length, Option.some.injEq] at hj
      rw [← hj]
      exact hc₀
    · have hwl : (ws.word s).length = (init.map fun c => (ws.word c).length).sum + 1 := by
        rw [← flatMap_spinePieces, hsp, List.flatMap_append, List.length_append, List.length_flatMap,
          List.flatMap_singleton, hc₀]
      have hsne : segs s ≠ [] := by
        intro h0
        rw [h0, List.length_nil] at hn
        omega
      have hone : (segs s).map (fun σ => P.len σ.1) = List.replicate (segs s).length 1 := by
        rw [List.eq_replicate_iff]
        exact ⟨by simp, fun b hb => by
          obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hb
          exact hseg σ hσ⟩
      rw [freshOffsets_lastFlag _ (by simp [hsp]) _ (fun j hj => by rw [List.length_map] at hj ⊢; exact hpf j hj),
        freshOffsets_lastFlag _ (by simpa using hsne) _ (fun j hj => by rw [List.length_map] at hj ⊢; exact hsf j hj),
        hone, List.dropLast_replicate, List.sum_replicate, smul_eq_mul, Nat.mul_one, hsp, List.map_append,
        List.map_singleton, List.dropLast_concat, hn, hwl]
      simp
  · have hnone : inReadOf NT ws l s t = none :=
      inReadOf_eq_none fun ns nt b hb => by simp [hIn, routeInFlags, hl] at hb
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [hnone] at h

/-- **The fresh outputs and the read inputs of a table of the route are aligned** (FreshReadOK, Lemma 14.34):
over the flags of the route, when a transport or a chart whose first output starts a strand has a target starting with
a piece of one letter and with a segment of one letter, and a transport has a source ending with a piece of one letter,
its segments one per letter of the source. -/
theorem freshAligned_route {NT : NodeTables S} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {chartL : ℕ → Bool} (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel)
    {ws : WordProgram} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {l s t : ℕ}
    (heads : headFresh transportLabel coreOf chartL l = true →
      (∃ c rest, spinePieces ws t = c :: rest ∧ (ws.word c).length = 1) ∧
        ∃ σ srest, segs t = σ :: srest ∧ P.len σ.1 = 1)
    (lasts : l = transportLabel →
      (∃ init c, spinePieces ws s = init ++ [c] ∧ (ws.word c).length = 1) ∧
        (∀ σ ∈ segs s, P.len σ.1 = 1) ∧ (segs s).length = (ws.word s).length) :
    FreshAligned NT ws P segs l s t := by
  have hpf : ∀ j, (pieceFlags NT ws l s t).getD j false =
      (decide (j = 0) && decide (j < (spinePieces ws t).length) && headFresh transportLabel coreOf chartL l) := by
    intro j; rw [pieceFlags, hNT, getD_routeFreshFlags]
  have hsf : ∀ j, segFresh NT segs l s t j =
      (decide (j = 0) && decide (j < (segs t).length) && headFresh transportLabel coreOf chartL l) := by
    intro j; rw [segFresh, segFlags, hNT, getD_routeFreshFlags]
  obtain ⟨hinP, hinS, hinO⟩ := inAligned_route (t := t) hIn lasts
  refine ⟨by rw [pieceFlags, hNT, length_routeFreshFlags], fun j c hj hf => ?_, fun j σ hj hf => ?_, ?_, hinP, hinS,
    hinO⟩
  · rw [hpf] at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨rfl, -⟩, hh⟩ := hf
    obtain ⟨⟨c', rest, hps, hc'⟩, -⟩ := heads hh
    rw [hps] at hj
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    rw [← hj]; exact hc'
  · rw [hsf] at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨rfl, -⟩, hh⟩ := hf
    obtain ⟨-, σ', srest, hsg, hσ'⟩ := heads hh
    rw [hsg] at hj
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    rw [← hj]; exact hσ'
  · rw [pieceFlags, segFlags, hNT, routeFreshFlags_eq, routeFreshFlags_eq]
    cases hh : headFresh transportLabel coreOf chartL l with
    | false =>
        rw [freshOffsets_eq_nil _ _ _ fun j _ => by simp [List.getD_eq_getElem?_getD],
          freshOffsets_eq_nil _ _ _ fun j _ => by simp [List.getD_eq_getElem?_getD]]
    | true =>
        obtain ⟨⟨c, rest, hps, hc⟩, σ, srest, hsg, hσ⟩ := heads hh
        rw [hps, hsg, List.map_cons, List.map_cons, List.length_cons, List.length_cons,
          show rest.length = (rest.map fun c => (ws.word c).length).length by simp,
          show srest.length = (srest.map fun σ => P.len σ.1).length by simp,
          freshOffsets_head, freshOffsets_head]

end Route

end SymPlGH.Record.Direct
