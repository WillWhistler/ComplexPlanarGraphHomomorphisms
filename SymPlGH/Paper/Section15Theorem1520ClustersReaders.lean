module

public import SymPlGH.Paper.Section15Theorem1520Clusters
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomTraceSelect

/-!
# The readers of a tree map fix it (Theorem 15.20, the string `T`)

A tree map is a tree read at every position (`Bend.readAll`). The reader put at a position fixes the term once
applied, being idempotent, and a later reader at another position commutes with it (`posReader_fix_read`). So after
the readers at every position, every position carries a reader slot whose reader fixes the term, whatever the nodes of
the tree (`exists_readAll_slots`). The pieces selected by these slots give a word of pieces whose readers fix the term
(`VerShared.exists_readerWord_fix_readAll`): `Θ_U u = u`, the tree map lands in the pieces of the string.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Bend
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **A reader step fixes its own position and keeps the fixed positions elsewhere** (Lemmas 13.18 and 15.17): the
reader put at position `|l|` fixes the term after it, and a reader at another position fixing the term before the step
fixes it after the step. -/
theorem posReader_fix_read {l r : List (Fin R.letters)} {a : Fin R.letters} (s : Expr R.signature [] (l ++ [a] ++ r))
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))) :
    R.posReader laws (l ++ [a] ++ r) l.length ℓ.2.2.2.1.2.2.2.val *
        R.termX laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))) ℓ =
      R.termX laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))) ℓ ∧
    ∀ (p i : ℕ), p ≠ l.length → R.posReader laws (l ++ [a] ++ r) p i * R.termX laws s ℓ.2.1 = R.termX laws s ℓ.2.1 →
      R.posReader laws (l ++ [a] ++ r) p i *
          R.termX laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))) ℓ =
        R.termX laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))) ℓ := by
  have hT := R.atUnit_term_comp laws s _ ℓ
  rw [R.termX_step laws _ ℓ.2.2, R.atUnit_term_read] at hT
  set ρ := ℓ.2.2.2.1.2.2 with hρ
  rw [hT]
  have hΘ := R.growOp_wordReader laws a r ρ.2.val ρ.2.isLt l
  simp only [Fin.eta] at hΘ
  refine ⟨?_, fun p i hp hfix => ?_⟩
  · split_ifs with c1 c2 c3
    · rw [hΘ, ← Matrix.mul_assoc, R.posReader_idem]
    all_goals first | simp | simp [R.growOp_zero]
  · split_ifs with c1 c2 c3
    · by_cases hlt : p < l.length
      · have hc := R.growOp_posReader_left laws r (R.twisted_wordReader laws a ρ.2) l p hlt i
        rw [R.slotAct_one] at hc
        exact R.fix_step hc hfix
      · have hge : l.length + 1 ≤ p := by omega
        obtain ⟨q', rfl⟩ : ∃ q', p = l.length + [a].length + q' := ⟨p - l.length - 1, by simp; omega⟩
        have hc := R.growOp_posReader_right laws r (R.rightLin_wordReader laws a ρ.2) l q' i
        exact R.fix_step hc hfix
    all_goals first | simp | simp [R.growOp_zero]

/-- **The positions fixed by readers**: every position of `Q` in the word carries a reader slot whose reader at that
position fixes the term. -/
def SlotsFixed {w : List (Fin R.letters)} (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (Q : List ℕ) : Prop :=
  ∀ (q : ℕ) (hq : q < w.length), q ∈ Q →
    ∃ i : Fin (R.readerCount w[q]), R.posReader laws w q i * R.termX laws t ℓ = R.termX laws t ℓ

/-- A cast reader block fixes its position and keeps the others. -/
theorem slotsFixed_cast_read (l r : List (Fin R.letters)) (a : Fin R.letters) {w : List (Fin R.letters)}
    (h : l ++ [a] ++ r = w) {t : Expr R.signature [] w} {Q : List ℕ}
    (hf : ∀ ℓ : Expr.Labels R.Perms R.readerCount t, R.SlotsFixed laws t ℓ Q)
    (ℓ : Expr.Labels R.Perms R.readerCount (castExpr rfl h (Expr.comp (castExpr rfl h.symm t)
      (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))))) :
    R.SlotsFixed laws (castExpr rfl h (Expr.comp (castExpr rfl h.symm t)
      (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))) ℓ (l.length :: Q) := by
  subst h
  intro q hq hmem
  obtain ⟨h1, h2⟩ := R.posReader_fix_read laws t ℓ
  by_cases hql : q = l.length
  · subst hql
    have ha : (l ++ [a] ++ r)[l.length] = a := by simp
    refine ⟨⟨(ℓ.2.2.2.1.2.2.2 : ℕ), by rw [ha]; exact ℓ.2.2.2.1.2.2.2.isLt⟩, ?_⟩
    exact h1
  · rcases List.mem_cons.mp hmem with h0 | hQ
    · exact absurd h0 hql
    · obtain ⟨i, hi⟩ := hf ℓ.2.1 q hq hQ
      exact ⟨i, h2 q i hql hi⟩

/-- A reader step at one position adds the position to the fixed ones. -/
theorem slotsFixed_readStep {w : List (Fin R.letters)} (q : ℕ) {t : Expr R.signature [] w} {Q : List ℕ}
    (hf : ∀ ℓ : Expr.Labels R.Perms R.readerCount t, R.SlotsFixed laws t ℓ Q) :
    ∀ ℓ : Expr.Labels R.Perms R.readerCount (readStep q t), R.SlotsFixed laws (readStep q t) ℓ (q :: Q) := by
  by_cases hq : q < w.length
  · rw [readStep_of_lt q t hq]
    intro ℓ
    have h := R.slotsFixed_cast_read laws _ _ _ (take_get_drop w q hq) hf ℓ
    have hl : (w.take q).length = q := by simp; omega
    rwa [hl] at h
  · rw [readStep_of_not_lt q t hq]
    intro ℓ p hp hmem
    rcases List.mem_cons.mp hmem with rfl | hQ
    · exact absurd hp hq
    · exact hf ℓ p hp hQ

/-- Readers at a list of positions add them to the fixed ones. -/
theorem slotsFixed_readList {w : List (Fin R.letters)} :
    ∀ (qs : List ℕ) {t : Expr R.signature [] w} {Q : List ℕ},
      (∀ ℓ : Expr.Labels R.Perms R.readerCount t, R.SlotsFixed laws t ℓ Q) →
      ∀ ℓ : Expr.Labels R.Perms R.readerCount (readList qs t), R.SlotsFixed laws (readList qs t) ℓ (qs.reverse ++ Q)
  | [], _, _, hf => by
    intro ℓ
    simpa [readList] using hf ℓ
  | q :: qs, t, Q, hf => by
    intro ℓ
    have h := slotsFixed_readList qs (R.slotsFixed_readStep laws q hf) ℓ
    simpa [readList] using h

/-- **After the readers at every position, every position carries a reader slot fixing the term**, whatever the
nodes of the tree (Theorem 15.20: `P_U u = u`). -/
theorem exists_readAll_slots {w : List (Fin R.letters)} (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount (readAll t)) :
    ∀ (q : ℕ) (hq : q < w.length),
      ∃ i : Fin (R.readerCount w[q]), R.posReader laws w q i * R.termX laws (readAll t) ℓ = R.termX laws (readAll t) ℓ := by
  intro q hq
  have h := R.slotsFixed_readList laws (List.range w.length) (t := t) (Q := []) (fun _ _ _ h => absurd h List.not_mem_nil) ℓ
  exact h q hq (by simp; omega)

end RecordDatum

namespace VerShared

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **The readers of a word of pieces fixing every position fix the map** (Lemma 15.17). -/
theorem readerWord_fix_of_posReaders {w : List (Fin R.letters)} (U : List (Fin V.pieces)) (h : U.map V.base = w)
    (X : R.OMap [] w) (hX : R.LeftLinear X)
    (hfix : ∀ (q : ℕ) (hq : q < U.length), R.posReader laws (U.map V.base) q (V.slotOf U[q]) *
      atUnit (R.regAlgebra laws) (ocast R rfl h.symm X) = atUnit (R.regAlgebra laws) (ocast R rfl h.symm X)) :
    ocomp laws (readerWord laws V.reader U) (ocast R rfl h.symm X) = ocast R rfl h.symm X := by
  subst h
  rw [ocast_rfl] at hfix ⊢
  have hfix' : R.selL laws (U.map V.base) (V.pieceSlots U) * atUnit (R.regAlgebra laws) X =
      atUnit (R.regAlgebra laws) X := by
    refine R.selL_mul_of_fix laws _ _ fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := V.mem_pieceSlots hx
    exact hfix q hq
  have hlhs : R.LeftLinear (ocomp laws (readerWord laws V.reader U) X) :=
    R.leftLinear_compNode laws (V.obimod_readerWord U).1 _
  have key : ∀ {F G : R.OMap [] (U.map V.base)}, R.LeftLinear F → R.LeftLinear G →
      atUnit (R.regAlgebra laws) F = atUnit (R.regAlgebra laws) G → F = G := by
    intro F G hF hG hFG
    rw [R.eq_leftExtend_atUnit laws hF, R.eq_leftExtend_atUnit laws hG, hFG]
  refine key hlhs hX ?_
  rw [ocomp, atUnit_compNode, V.atUnit_readerWord U, hfix']

/-- **The readers of the pieces selected by the readers of a tree map fix it** (Lemma 15.17 and Theorem 15.20): for a
selection `sel` of pieces over the letters by their reader slots, the word of pieces selected at the reader slots of
the readers at every position of any tree has its readers fixing the term. -/
theorem exists_readerWord_fix_readAll (sel : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
    (hsel : ∀ a ∈ Set.range V.base, ∀ i, (V.slotOf (sel a (some i)) : ℕ) = i.val)
    {w : List (Fin R.letters)} (hbase : ∀ a ∈ w, ∀ o, V.base (sel a o) = a) (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount (readAll t)) :
    ∃ (U : List (Fin V.pieces)) (h : U.map V.base = w),
      ocomp laws (readerWord laws V.reader U) (ocast R rfl h.symm (termOf R laws (readAll t) ℓ)) =
        ocast R rfl h.symm (termOf R laws (readAll t) ℓ) := by
  classical
  choose sl hsl using R.exists_readAll_slots laws t ℓ
  let U : List (Fin V.pieces) := List.ofFn fun q : Fin w.length => sel w[q] (some (sl q q.2))
  have hU : U.map V.base = w := by
    apply List.ext_getElem (by simp [U])
    intro i h1 h2
    simp only [U, List.getElem_map, List.getElem_ofFn]
    exact hbase _ (List.getElem_mem _) _
  refine ⟨U, hU, V.readerWord_fix_of_posReaders U hU _ (R.term_leftLinear laws _ ℓ) fun q hq => ?_⟩
  have hqw : q < w.length := by simpa [U] using hq
  have hUq : U[q] = sel w[q] (some (sl q hqw)) := by simp [U]
  have hs : (V.slotOf U[q] : ℕ) = (sl q hqw : ℕ) := by
    rw [hUq]
    exact hsel _ ⟨sel w[q] (some (sl q hqw)), hbase _ (List.getElem_mem hqw) _⟩ _
  rw [hs]
  revert hU
  generalize U.map V.base = w'
  intro hU
  subst hU
  exact hsl q hqw

end VerShared

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open Bend

section Slots

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- The labels of a cast expression as labels of the expression. -/
def castLabels {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    Expr.Labels G readers (castExpr rfl h e) → Expr.Labels G readers e := by
  subst h
  exact id

/-- **The parts of the labels of a reader step**: the labels of the state before the step and, below the length,
the slot of the reader put at the position. -/
def readStepParts {w : List (Fin n)} (q : ℕ) (t : Expr S [] w) :
    Expr.Labels G readers (readStep q t) → Expr.Labels G readers t × Option ℕ :=
  if hq : q < w.length then fun ℓ =>
    let ℓc := castLabels (take_get_drop w q hq) _ (cast (congrArg (Expr.Labels G readers) (readStep_of_lt q t hq)) ℓ)
    (castLabels (take_get_drop w q hq).symm t ℓc.2.1, some ℓc.2.2.2.1.2.2.2.val)
  else fun ℓ => (cast (congrArg (Expr.Labels G readers) (readStep_of_not_lt q t hq)) ℓ, none)

/-- The labels of the state inside readers at a list of positions. -/
def readListInner : ∀ (qs : List ℕ) {w : List (Fin n)} (t : Expr S [] w),
    Expr.Labels G readers (readList qs t) → Expr.Labels G readers t
  | [], _, _, ℓ => ℓ
  | q :: qs, _, t, ℓ => (readStepParts q t (readListInner qs (readStep q t) ℓ)).1

/-- **The slots of the readers at a list of positions**, each with its position. -/
def readListSlots : ∀ (qs : List ℕ) {w : List (Fin n)} (t : Expr S [] w),
    Expr.Labels G readers (readList qs t) → List (ℕ × ℕ)
  | [], _, _, _ => []
  | q :: qs, _, t, ℓ =>
      ((readStepParts q t (readListInner qs (readStep q t) ℓ)).2.map fun i => (q, i)).toList ++
        readListSlots qs (readStep q t) ℓ

/-- **The reader slot at a position of a tree read at every position**: the slot of the reader put there. -/
def readAllSlot {w : List (Fin n)} (t : Expr S [] w) (ℓ : Expr.Labels G readers (readAll t)) (p : ℕ) : Option ℕ :=
  ((readListSlots (List.range w.length) t ℓ).find? fun x => x.1 = p).map Prod.snd

end Slots

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open Bend
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- The term of an expression at labels carried along an equality of expressions. -/
theorem termX_cast_eq {u v : List (Fin R.letters)} {E E' : Expr R.signature u v} (h : E = E')
    (ℓ : Expr.Labels R.Perms R.readerCount E) :
    R.termX laws E' (cast (congrArg (Expr.Labels R.Perms R.readerCount) h) ℓ) = R.termX laws E ℓ := by
  subst h
  rfl

/-- **The parts of a cast reader block**: the slot put at the position fixes it, and the fixed positions elsewhere
stay fixed. -/
theorem fix_castRead (l r : List (Fin R.letters)) (a : Fin R.letters) {w : List (Fin R.letters)}
    (h : l ++ [a] ++ r = w) (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount (castExpr rfl h (Expr.comp (castExpr rfl h.symm t)
      (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))))) :
    (∃ i : Fin (R.readerCount a), (i : ℕ) = ((castLabels h _ ℓ).2.2.2.1.2.2.2 : ℕ) ∧
      R.posReader laws w l.length i * R.termX laws _ ℓ = R.termX laws _ ℓ) ∧
    ∀ (p i : ℕ), p ≠ l.length →
      R.posReader laws w p i * R.termX laws t (castLabels h.symm t (castLabels h _ ℓ).2.1) =
        R.termX laws t (castLabels h.symm t (castLabels h _ ℓ).2.1) →
      R.posReader laws w p i * R.termX laws _ ℓ = R.termX laws _ ℓ := by
  subst h
  obtain ⟨h1, h2⟩ := R.posReader_fix_read laws t ℓ
  exact ⟨⟨ℓ.2.2.2.1.2.2.2, rfl, h1⟩, h2⟩

/-- **The parts of a reader step fix the term**: the slot put at the position, below the length, fixes it, and the
fixed positions elsewhere stay fixed. -/
theorem fix_readStep {w : List (Fin R.letters)} (q : ℕ) (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount (readStep q t)) :
    (∀ i, (readStepParts q t ℓ).2 = some i → ∃ hq : q < w.length, i < R.readerCount w[q] ∧
      R.posReader laws w q i * R.termX laws (readStep q t) ℓ = R.termX laws (readStep q t) ℓ) ∧
    (q < w.length → (readStepParts q t ℓ).2.isSome) ∧
    ∀ (p i : ℕ), p ≠ q →
      R.posReader laws w p i * R.termX laws t (readStepParts q t ℓ).1 = R.termX laws t (readStepParts q t ℓ).1 →
      R.posReader laws w p i * R.termX laws (readStep q t) ℓ = R.termX laws (readStep q t) ℓ := by
  by_cases hq : q < w.length
  · have hl : (w.take q).length = q := by simp; omega
    have hE := readStep_of_lt q t hq
    set ℓ' := cast (congrArg (Expr.Labels R.Perms R.readerCount) hE) ℓ with hℓ'
    have hT : R.termX laws (readStep q t) ℓ = R.termX laws _ ℓ' := (R.termX_cast_eq laws hE ℓ).symm
    obtain ⟨⟨i₀, hi₀, hfix₀⟩, hkeep⟩ := R.fix_castRead laws _ _ _ (take_get_drop w q hq) t ℓ'
    have hparts : readStepParts q t ℓ = (castLabels (take_get_drop w q hq).symm t
        (castLabels (take_get_drop w q hq) _ ℓ').2.1,
        some ((castLabels (take_get_drop w q hq) _ ℓ').2.2.2.1.2.2.2 : ℕ)) := by
      unfold readStepParts
      rw [dif_pos hq]
    refine ⟨fun i hi => ⟨hq, ?_, ?_⟩, fun _ => by rw [hparts]; rfl, fun p i hp hfix => ?_⟩
    · rw [hparts] at hi
      simp only [Option.some.injEq] at hi
      rw [← hi, ← hi₀]
      exact i₀.isLt
    · rw [hparts] at hi
      simp only [Option.some.injEq] at hi
      rw [hl] at hfix₀
      rw [hT, ← hi, ← hi₀]
      exact hfix₀
    · rw [hparts] at hfix
      rw [hT]
      exact hkeep p i (by rw [hl]; exact hp) hfix
  · have hE := readStep_of_not_lt q t hq
    have hparts : readStepParts q t ℓ = (cast (congrArg (Expr.Labels R.Perms R.readerCount) hE) ℓ, none) := by
      unfold readStepParts
      rw [dif_neg hq]
    refine ⟨fun i hi => by rw [hparts] at hi; exact absurd hi (by simp), fun h => absurd h hq,
      fun p i _ hfix => ?_⟩
    rw [hparts] at hfix
    rw [← R.termX_cast_eq laws hE ℓ]
    exact hfix

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open Bend
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- Pairs of positions and reader slots whose readers fix a term, the slots lying below the reader counts. -/
def PairsFix {w : List (Fin R.letters)} (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (P : List (ℕ × ℕ)) : Prop :=
  ∀ x ∈ P, ∃ hx : x.1 < w.length, x.2 < R.readerCount w[x.1] ∧ R.posReader laws w x.1 x.2 * X = X

/-- **The slots of the readers at a list of distinct positions fix the term**, with the pairs fixed before at other
positions. -/
theorem pairsFix_readList {w : List (Fin R.letters)} :
    ∀ (qs : List ℕ), qs.Nodup → ∀ (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount (readList qs t))
      (P : List (ℕ × ℕ)), (∀ x ∈ P, x.1 ∉ qs) →
      R.PairsFix laws (R.termX laws t (readListInner qs t ℓ)) P →
      R.PairsFix laws (R.termX laws (readList qs t) ℓ) (P ++ readListSlots qs t ℓ)
  | [], _, t, ℓ, P, _, hP => by
    show R.PairsFix laws (R.termX laws t ℓ) (P ++ [])
    rw [List.append_nil]
    exact hP
  | q :: qs, hnd, t, ℓ, P, hPq, hP => by
    obtain ⟨hq_nd, hqs⟩ := List.nodup_cons.mp hnd
    set ℓ' := readListInner qs (readStep q t) ℓ with hℓ'
    obtain ⟨h1, -, h3⟩ := R.fix_readStep laws q t ℓ'
    have hP' : R.PairsFix laws (R.termX laws (readStep q t) ℓ')
        (P ++ ((readStepParts q t ℓ').2.map fun i => (q, i)).toList) := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨hlt, hrc, hfix⟩ := hP x hx
        exact ⟨hlt, hrc, h3 x.1 x.2 (fun h => hPq x hx (h ▸ List.mem_cons_self)) hfix⟩
      · cases ho : (readStepParts q t ℓ').2 with
        | none => rw [ho] at hx; simp at hx
        | some i =>
          rw [ho] at hx
          simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hx
          subst hx
          obtain ⟨hq, hrc, hfix⟩ := h1 i ho
          exact ⟨hq, hrc, hfix⟩
    have h := pairsFix_readList qs hqs (readStep q t) ℓ _ (fun x hx h => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hPq x hx (List.mem_cons_of_mem _ h)
      · cases ho : (readStepParts q t ℓ').2 with
        | none => rw [ho] at hx; simp at hx
        | some i =>
          rw [ho] at hx
          simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hx
          subst hx
          exact hq_nd h) hP'
    have e : P ++ readListSlots (q :: qs) t ℓ =
        (P ++ ((readStepParts q t ℓ').2.map fun i => (q, i)).toList) ++ readListSlots qs (readStep q t) ℓ := by
      simp only [readListSlots, List.append_assoc, hℓ']
    rw [e]
    exact h

/-- Every position below the length carries a slot of the readers at the positions of a list containing it. -/
theorem exists_mem_readListSlots {w : List (Fin R.letters)} :
    ∀ (qs : List ℕ) (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount (readList qs t)) (p : ℕ),
      p < w.length → p ∈ qs → ∃ i, (p, i) ∈ readListSlots qs t ℓ
  | [], _, _, _, _, h => absurd h List.not_mem_nil
  | q :: qs, t, ℓ, p, hp, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem
    · have hs : (readStepParts p t (readListInner qs (readStep p t) ℓ)).2.isSome := by
        unfold readStepParts
        rw [dif_pos hp]
        rfl
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨i, List.mem_append_left _ (by rw [hi]; simp)⟩
    · obtain ⟨i, hi⟩ := exists_mem_readListSlots qs (readStep q t) ℓ p hp hmem
      exact ⟨i, List.mem_append_right _ hi⟩

/-- **The reader slot at every position of a tree read at every position fixes the term**, whatever the nodes of the
tree (Theorem 15.20: `P_U u = u`). -/
theorem readAllSlot_fix {w : List (Fin R.letters)} (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount (readAll t)) (p : ℕ) (hp : p < w.length) :
    ∃ i, readAllSlot t ℓ p = some i ∧ i < R.readerCount w[p] ∧
      R.posReader laws w p i * R.termX laws (readAll t) ℓ = R.termX laws (readAll t) ℓ := by
  have hfix := R.pairsFix_readList laws (List.range w.length) List.nodup_range t ℓ [] (by simp) (by simp [PairsFix])
  simp only [List.nil_append] at hfix
  obtain ⟨i₀, hi₀⟩ := R.exists_mem_readListSlots (List.range w.length) t ℓ p hp (List.mem_range.mpr hp)
  obtain ⟨x, hx, hxp⟩ : ∃ x, (readListSlots (List.range w.length) t ℓ).find? (fun x => x.1 = p) = some x ∧ x.1 = p := by
    cases hf : (readListSlots (List.range w.length) t ℓ).find? (fun x => x.1 = p) with
    | none =>
      have := List.find?_eq_none.mp hf _ hi₀
      simp at this
    | some x => exact ⟨x, rfl, by simpa using List.find?_some hf⟩
  obtain ⟨hlt, hrc, hfx⟩ := hfix x (List.mem_of_find?_eq_some hx)
  subst hxp
  exact ⟨x.2, by unfold readAllSlot; rw [hx]; rfl, hrc, hfx⟩

end RecordDatum

namespace VerShared

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **The word of pieces of a tree read at every position**: at every position the piece selected by the reader slot
put there. -/
def readAllPieces (sel : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
    {w : List (Fin R.letters)} (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount (readAll t)) :
    List (Fin V.pieces) :=
  List.ofFn fun q : Fin w.length => sel w[q] ((readAllSlot t ℓ q).bind fun i =>
    if h : i < R.readerCount w[q] then some ⟨i, h⟩ else none)

/-- The word of pieces of a tree read at every position lies over its word. -/
theorem readAllPieces_map (sel : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
    {w : List (Fin R.letters)} (hbase : ∀ a ∈ w, ∀ o, V.base (sel a o) = a) (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount (readAll t)) : (V.readAllPieces sel t ℓ).map V.base = w := by
  apply List.ext_getElem (by simp [readAllPieces])
  intro i h1 h2
  simp only [readAllPieces, List.getElem_map, List.getElem_ofFn]
  exact hbase _ (List.getElem_mem _) _

/-- **The readers of the word of pieces of a tree read at every position fix it** (Lemma 15.17 and Theorem 15.20). -/
theorem readerWord_readAllPieces (sel : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
    (hsel : ∀ a ∈ Set.range V.base, ∀ i, (V.slotOf (sel a (some i)) : ℕ) = i.val)
    {w : List (Fin R.letters)} (hbase : ∀ a ∈ w, ∀ o, V.base (sel a o) = a) (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount (readAll t)) :
    ocomp laws (readerWord laws V.reader (V.readAllPieces sel t ℓ))
        (ocast R rfl (V.readAllPieces_map sel hbase t ℓ).symm (termOf R laws (readAll t) ℓ)) =
      ocast R rfl (V.readAllPieces_map sel hbase t ℓ).symm (termOf R laws (readAll t) ℓ) := by
  refine V.readerWord_fix_of_posReaders _ (V.readAllPieces_map sel hbase t ℓ) _ (R.term_leftLinear laws _ ℓ)
    fun q hq => ?_
  have hqw : q < w.length := by simpa [readAllPieces] using hq
  obtain ⟨i, hi, hrc, hfix⟩ := R.readAllSlot_fix laws t ℓ q hqw
  have hUq : (V.readAllPieces sel t ℓ)[q] = sel w[q] (some ⟨i, hrc⟩) := by
    simp [readAllPieces, hi, hrc]
  have hs : (V.slotOf (V.readAllPieces sel t ℓ)[q] : ℕ) = i := by
    rw [hUq]
    exact hsel _ ⟨sel w[q] (some ⟨i, hrc⟩), hbase _ (List.getElem_mem hqw) _⟩ _
  rw [hs]
  clear hUq hs
  revert hq
  generalize (V.readAllPieces_map sel hbase t ℓ) = hU
  revert hU
  generalize V.readAllPieces sel t ℓ = U
  intro hU _
  subst hU
  rw [ocast_rfl]
  exact hfix

end VerShared

end SymPlGH.Evaluation.Odd.Record
