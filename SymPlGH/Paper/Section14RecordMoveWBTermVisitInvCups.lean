module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvFaceSteps

/-!
# The unshaded bigon on records: the cups placed along a reading (proof of Theorem 14.10, `The diagram`)

The letter positions of the cups in a reading (`WBVisitKeys.cupPositions`) are read item by item (`cupStartPositions`). When the
reading is made of single items and cups (`CupBlocks`), placing the cups at these positions from left to right turns
the items of the content read along the reading without the cups into the items read along the whole reading
(`FaceAt.cupsAt`), two expression nodes for each cup.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The item is the first side of a cup of the list. -/
def isCupStart (C : List (RItem × RItem)) (it : RItem) : Bool := C.any fun c => c.1.ks == it.ks

/-- **The positions of the cup starts of a reading**, item by item, from the position `pre`. -/
def cupStartPositions (len : RItem → ℕ) (C : List (RItem × RItem)) : ℕ → List RItem → List ℕ
  | _, [] => []
  | pre, a :: rest => (if isCupStart C a then [pre] else []) ++ cupStartPositions len C (pre + len a) rest

theorem posList_eq (len : RItem → ℕ) (C : List (RItem × RItem)) : ∀ (N : List RItem) (pre : ℕ),
    ((List.range N.length).filter (fun j => C.any fun c => some c.1.ks == (N[j]?).map RItem.ks)).map
      (fun j => pre + ((N.take j).map len).sum) = cupStartPositions len C pre N
  | [], _ => rfl
  | a :: rest, pre => by
    have ih := posList_eq len C rest (pre + len a)
    have hhead : (C.any fun c => some c.1.ks == ((a :: rest)[0]?).map RItem.ks) = isCupStart C a := by
      simp [isCupStart]
    have e₂ : List.filter ((fun j => C.any fun c => some c.1.ks == ((a :: rest)[j]?).map RItem.ks) ∘ Nat.succ)
        (List.range rest.length) = List.filter (fun j => C.any fun c => some c.1.ks == (rest[j]?).map RItem.ks)
          (List.range rest.length) := by
      congr 1
    have e₃ : ((fun j => pre + (((a :: rest).take j).map len).sum) ∘ Nat.succ) =
        fun j => pre + len a + ((rest.take j).map len).sum := by
      funext j; simp; omega
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, hhead, List.filter_map, e₂]
    simp only [cupStartPositions]
    cases isCupStart C a
    · simp only [Bool.false_eq_true, if_false, List.nil_append, List.map_map, e₃, ih]
    · simp only [if_true, List.map_cons, List.map_map, e₃, ih, List.cons_append, List.nil_append,
        List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]

theorem cupPositions_eq (r : Record) (C : List (RItem × RItem)) (N : List RItem) :
    WBVisitKeys.cupPositions r C N = cupStartPositions (fun it => (r.program.word it.node).length) C 0 N := by
  rw [← posList_eq]
  unfold WBVisitKeys.cupPositions itemsLen
  simp

namespace Record.FaceAt

variable {W : RItem → Word}

/-- **The cups placed at the positions of the cup starts** of a reading made of single items and cups. -/
theorem cupsAt (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters Gen)
    {fi P : ℕ} {C : List (RItem × RItem)} {len : RItem → ℕ} (hlen : ∀ a, (W a).length = len a)
    (hnc : ∀ c ∈ C, ∀ c' ∈ C, c.2.ks ≠ c'.1.ks) :
    ∀ (rest : List RItem), CupBlocks C rest → ∀ (A : List RItem) (s : Record),
      s.GState K Kt letters bank Gen → fi < s.faces.length → P < s.program.length →
      (∀ c ∈ C, ∀ a ∈ rest, a.ks = c.1.ks → W a = s.program.word P) →
      (∀ c ∈ C, ∀ a ∈ rest, a.ks = c.2.ks → W a = WordNode.dualWord (s.program.word P)) →
      s.FaceAt K fi (A ++ rest.filter fun it => !WBVisitKeys.inCups C it) W →
      (Record.cupsAt P fi (cupStartPositions len C (A.map len).sum rest) s).GState K Kt letters bank Gen ∧
        (Record.cupsAt P fi (cupStartPositions len C (A.map len).sum rest) s).FaceAt K fi (A ++ rest) W ∧
        (Record.cupsAt P fi (cupStartPositions len C (A.map len).sum rest) s).exprs.length =
          s.exprs.length + 2 * (cupStartPositions len C (A.map len).sum rest).length ∧
        (Record.cupsAt P fi (cupStartPositions len C (A.map len).sum rest) s).program = s.program ∧
        s.FaceStep (Record.cupsAt P fi (cupStartPositions len C (A.map len).sum rest) s) fi
  | [], .nil, A, s, hg, hfi, _, _, _, h => by
    refine ⟨hg, by simpa [cupStartPositions, Record.cupsAt] using h, by simp [cupStartPositions, Record.cupsAt], by simp [cupStartPositions, Record.cupsAt], ?_⟩
    simpa [cupStartPositions, Record.cupsAt] using Record.FaceStep.refl s fi hfi
  | a :: rest, .one _ _ ha hb, A, s, hg, hfi, hP, hw₁, hw₂, h => by
    have hca : isCupStart C a = false := by
      unfold isCupStart
      unfold WBVisitKeys.inCups at ha
      rw [List.any_eq_false] at ha ⊢
      intro c hc e
      exact ha c hc (by rw [e]; rfl)
    have hfil : (a :: rest).filter (fun it => !WBVisitKeys.inCups C it) =
        a :: rest.filter (fun it => !WBVisitKeys.inCups C it) := by simp [ha]
    rw [hfil] at h
    have ih := cupsAt hdim PL M hlen hnc rest hb (A ++ [a]) s hg hfi hP
      (fun c hc x hx => hw₁ c hc x (List.mem_cons_of_mem _ hx))
      (fun c hc x hx => hw₂ c hc x (List.mem_cons_of_mem _ hx)) (by simpa using h)
    have hpl : cupStartPositions len C (A.map len).sum (a :: rest) = cupStartPositions len C ((A ++ [a]).map len).sum rest := by
      simp [cupStartPositions, hca]
    rw [hpl]
    simpa using ih
  | a :: b :: rest, .cup _ _ _ c hc hac hbc hr, A, s, hg, hfi, hP, hw₁, hw₂, h => by
    have hca : isCupStart C a = true := by
      unfold isCupStart; exact List.any_eq_true.mpr ⟨c, hc, by simp [hac]⟩
    have hcb : isCupStart C b = false := by
      unfold isCupStart
      simp only [List.any_eq_false, beq_iff_eq]
      intro c' hc' e
      exact hnc c hc c' hc' (hbc.symm.trans e.symm)
    have hia : WBVisitKeys.inCups C a = true := by
      unfold WBVisitKeys.inCups; exact List.any_eq_true.mpr ⟨c, hc, by simp [hac]⟩
    have hib : WBVisitKeys.inCups C b = true := by
      unfold WBVisitKeys.inCups; exact List.any_eq_true.mpr ⟨c, hc, by simp [hbc]⟩
    have hfil : (a :: b :: rest).filter (fun it => !WBVisitKeys.inCups C it) =
        rest.filter (fun it => !WBVisitKeys.inCups C it) := by simp [hia, hib]
    rw [hfil] at h
    have hwa := hw₁ c hc a List.mem_cons_self hac
    have hwb := hw₂ c hc b (List.mem_cons_of_mem _ List.mem_cons_self) hbc
    have hpos : (A.map fun x => (W x).length).sum = (A.map len).sum := by
      congr 1; exact List.map_congr_left fun x _ => hlen x
    obtain ⟨g₁, f₁, l₁, p₁, fa₁⟩ := cupFace hg hdim PL M hfi h hP hwa hwb
    rw [hpos] at g₁ f₁ l₁ p₁ fa₁
    have hfi₁ : fi < (s.cupFace P fi (A.map len).sum).faces.length := by rw [fa₁]; simpa using hfi
    have ih := cupsAt hdim PL M hlen hnc rest hr (A ++ [a, b]) (s.cupFace P fi (A.map len).sum) g₁ hfi₁
      (by rw [p₁]; exact hP)
      (fun c hc x hx => by rw [p₁]; exact hw₁ c hc x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      (fun c hc x hx => by rw [p₁]; exact hw₂ c hc x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      (by simpa using f₁)
    have hpl : cupStartPositions len C (A.map len).sum (a :: b :: rest) =
        (A.map len).sum :: cupStartPositions len C ((A ++ [a, b]).map len).sum rest := by
      simp [cupStartPositions, hca, hcb, Nat.add_assoc]
    rw [hpl]
    have hrw : Record.cupsAt P fi ((A.map len).sum :: cupStartPositions len C ((A ++ [a, b]).map len).sum rest) s =
        Record.cupsAt P fi (cupStartPositions len C ((A ++ [a, b]).map len).sum rest) (s.cupFace P fi (A.map len).sum) := rfl
    rw [hrw]
    obtain ⟨g₂, f₂, l₂, p₂, st₂⟩ := ih
    refine ⟨g₂, by simpa using f₂, by rw [l₂, l₁]; simp; ring, by rw [p₂, p₁], ?_⟩
    obtain ⟨fm, hfo, -⟩ := h
    exact (Record.FaceStep.of_swap (cupFace_swap hfi hfo P _)).trans hfi (fun h hh => (hg.below.forms h hh).1) st₂

end Record.FaceAt

end SymPlGH.Paper.Section14Record
