module

public import SymPlGH.Decision.Compile.Bal.PosSearch
public import SymPlGH.Decision.Even.WordRead

/-!
# The model of an even certificate

See Section 42. A true sentence of a
shape gives passing data in the model read from its action slots (`Shape.listed_slot_of_compileV`: the
slot model of `Shape.slotModel` with its slot data). When the reference is `ℂ` (`kdim = 1`, with the
literal identity as the action of its basis element on every letter) and there are no symmetric letters,
that model has identity flat projections on every letter list, the empty list included, and
one-dimensional symmetric words (`Shape.slotModel_evenFlat`): the size hypotheses `EvenFlat` of the even
branch.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.RealTest
open SymPlGH.Decision.Run

/-- **A true sentence gives passing data in the slot model.** As `Shape.listed_of_compileV`, with the
model named: the model read from the action slots, with its slot data. -/
theorem Shape.listed_slot_of_compileV (s : Shape) (ts : List TestSpec) (L : List ℝ)
    (h : (s.compileV ts).Holds (envOf L)) :
    ∃ A : ℕ → FM, (∀ k, Boxed (s.rows k) (s.cols k) (A k)) ∧ s.Lits L A ∧ s.Extra A ∧
      ∃ ha : s.ActionChecks A, s.SymChecks A ∧ (Shape.slotModel ha).slotDt.Matches ∧
        (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt ∧
        (Shape.slotModel ha).ReplicaAt ts := by
  unfold Shape.compileV at h
  rw [holds_exN] at h
  obtain ⟨Lu, hlen, h⟩ := h
  rw [holds_andF] at h
  have hsy : ∀ φ ∈ s.symF s.mvar, φ.Holds (prepend Lu (envOf L)) :=
    fun φ hφ => h φ (List.mem_append_left _ (List.mem_append_right _ hφ))
  replace h : ∀ φ ∈ s.litF ++ s.checksF s.mvar ++ s.actF s.mvar ++ ts.flatMap s.replicaF,
      φ.Holds (prepend Lu (envOf L)) := fun φ hφ => by
    rcases List.mem_append.1 hφ with hφ | hφ
    · exact h φ (List.mem_append_left _ (List.mem_append_left _ hφ))
    · exact h φ (List.mem_append_right _ hφ)
  let A : ℕ → FM := fun k => SM.eval (prepend Lu (envOf L)) (s.mvar k)
  have hb : ∀ k, Boxed (s.rows k) (s.cols k) (A k) := fun k => by
    simp only [A, Shape.eval_mvar]; exact boxed_fbox _ _ _
  have hM : ∀ k, SM.eval (prepend Lu (envOf L)) (s.mvar k) = s.mat A k := by
    intro k; rw [Shape.mat, fbox_of_boxed (hb k)]
  have hc : ∀ φ ∈ s.checksF s.mvar, φ.Holds (prepend Lu (envOf L)) :=
    fun φ hφ => h φ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hφ)))
  have ha : s.ActionChecks A :=
    (Shape.actF_iff hM).1 fun φ hφ => h φ (List.mem_append_left _ (List.mem_append_right _ hφ))
  have hrep : ∀ φ ∈ ts.flatMap s.replicaF, φ.Holds (prepend Lu (envOf L)) :=
    fun φ hφ => h φ (List.mem_append_right _ hφ)
  have hS : (Shape.slotModel ha).SlotsRead :=
    ((Shape.slotModel ha).slotsRead_iff hM).2 fun φ hφ => hc φ (by
      simp only [Shape.checksF, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hφ))))))))))))
  have hD := Model.slotDt_matches hS
  have hl := (((Shape.slotModel ha).checks_iff hM hD).1 hc).1
  exact ⟨A, hb, (s.lits_iff L Lu hlen).1 fun φ hφ =>
      h φ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hφ))),
    (s.extra_iff hM).2 fun φ hφ => hc φ (by simp only [Shape.checksF, List.mem_append]; exact Or.inr hφ),
    ha, (Shape.symF_iff hM).1 hsy, hD, hl, ((Shape.slotModel ha).replicaF_iff hM hl.slots ts).1 hrep⟩

/-- In the slot model with the reference `ℂ`, the flat projection of the empty letter list is the
identity of size one. -/
theorem Shape.slotModel_fP_nil {s : Shape} {A : ℕ → FM} (h : s.ActionChecks A) (hk : s.kdim = 1) :
    (Shape.slotModel h).r.fP [] = fid (szL (Shape.slotModel h).r.dim []) := by
  show (s.slotData h).flatP (canonW []) = _
  unfold BalData.flatP
  refine (matE_one ((Shape.slotData h).bnum (canonW []))).trans ?_
  simp [szL, hk, canonW]

/-- The shape has the reference `ℂ`: one basis element, acting on the reference and on every letter by
the literal identity. -/
structure ScalarRef (s : Shape) (A : ℕ → FM) : Prop where
  kdim : s.kdim = 1
  actL : ∀ c, fbox (s.cdim c) (s.cdim c) (s.mat A (s.actLIdx c 0)) = fid (s.cdim c)
  actR : ∀ c, fbox (s.cdim c) (s.cdim c) (s.mat A (s.actRIdx c 0)) = fid (s.cdim c)

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) (hs : ScalarRef s A)
include hs

/-- The size of `c :: l` is the dimension of `c` times the size of `l`. -/
theorem szL_cons' (c : ℕ) (l : List ℕ) : szL M.r.dim (c :: l) = M.r.dim c * szL M.r.dim l := by
  simp [szL]

/-- In a full model with scalar reference, the left action on a single letter is the identity. -/
theorem lact_single (hF : M.Full) (c : ℕ) : M.r.lact [c] 0 = fid (M.r.dim c) := by
  rw [hF.lact c 0 (by rw [hs.kdim]; exact Nat.one_pos), hs.actL c, ← hF.dim c]

/-- In a full model, the left action of the first reference coordinate is the identity. -/
theorem lact_scalar (hF : M.Full) : ∀ l : List ℕ, l ≠ [] → M.r.lact l 0 = fid (szL M.r.dim l)
  | [], h => absurd rfl h
  | [c], _ => by rw [lact_single M hs hF c]; simp [szL]
  | c :: d :: l, _ => by
    rw [M.lact_cons c (d :: l) (by simp) 0, lact_single M hs hF c, szL_cons' M hs c (d :: l), fkron_fid]

/-- In a full model, the right action of the first reference coordinate on a letter is the
    identity. -/
theorem ract_scalar (hF : M.Full) (c : ℕ) : M.r.ract [c] 0 = fid (M.r.dim c) := by
  rw [hF.ract c 0 (by rw [hs.kdim]; exact Nat.one_pos), hs.actR c, ← hF.dim c]

/-- In a full model with scalar reference, every flat projection is the identity. -/
theorem fProgram_scalar (hF : M.Full) : ∀ l : List ℕ, l ≠ [] → M.r.fP l = fid (szL M.r.dim l)
  | [], h => absurd rfl h
  | [c], _ => by rw [M.fProgram_single c]; simp [szL]
  | c :: d :: l, _ => by
    rw [M.fProgram_cons c (d :: l) (by simp), hs.kdim, Finset.sum_range_one, ract_scalar M hs hF c,
      lact_scalar M hs hF (d :: l) (by simp), fProgram_scalar hF (d :: l) (by simp),
      fmul_fid_left (boxed_fid _), fmul_fid_left (boxed_fid _), fkron_fid, szL_cons' M hs c (d :: l)]

omit hs in
/-- With a one-dimensional reference, the unit of the model has size one. -/
theorem osz_unit (hk : s.kdim = 1) : M.r.osz (𝟙_ M.C) = 1 := by
  simp only [FlatCat.osz, M.r.ol_unit, M.u_eq, szL, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, M.dim_zero, hk]

/-- Without symmetric letters, every realized symmetric word has size one. -/
theorem osz_sym (hn : s.nsym = 0) : ∀ V : Word s.Sym, M.r.osz (real M.D V) = 1
  | .empty => osz_unit M hs.kdim
  | .letter a => by have := a.isLt; omega
  | .tensor U V => by
    show M.r.osz (real M.D U ⊗ real M.D V) = 1
    rw [osz_tensor, osz_sym hn U, osz_sym hn V]

end Model

/-- **The slot model of an even certificate satisfies the size hypotheses of the even branch**
(Section 42: reference `ℂ`, no symmetric letters). -/
theorem Shape.slotModel_evenFlat {s : Shape} {A : ℕ → FM} (h : s.ActionChecks A) (hs : ScalarRef s A)
    (hn : s.nsym = 0) :
    EvenFlat (Shape.slotModel h).r (Shape.slotModel h).R (Shape.slotModel h).D where
  fP l := by
    rcases l with _ | ⟨c, l⟩
    · exact Shape.slotModel_fP_nil h hs.kdim
    · exact Model.fProgram_scalar (Shape.slotModel h) hs (Shape.slotModel_full h) (c :: l) (by simp)
  sym := Model.osz_sym (Shape.slotModel h) hs hn

end SymPlGH.Decision.Even
