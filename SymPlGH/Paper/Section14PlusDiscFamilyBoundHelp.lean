module

public import SymPlGH.Paper.Section14PlusC1BankFm
public import SymPlGH.Paper.Section14PlusDiscFamilyCandPaths

/-! The matrix and station calculations for a C1 body depend on the raw arrangement
only through the port and the number of holes once its reduced items are fixed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

set_option hygiene false in
local notation "𝐈" => C1RItem S R.Perms readers H M.blocks
set_option hygiene false in
local notation "𝐓𝐥" => C1RTail S R.Perms readers

variable {r : ℕ} (dir : Fin r → M.PRow) (topC : Fin r → R.Perms)
  (ρ : H) (c : Fin M.blocks) (l₀ : List (ArrItem n)) (t₀ : List (List (Fin n)))
  {u : List (Fin n)} (Λ' : Expr S u (decodeArr S l₀ t₀).1)
  {Λs : Type} (μΛF : Λs → Expr.Labels R.Perms readers Λ') (itemsL : Λs → List 𝐈) (tailL : Λs → 𝐓𝐥)
  (guard : Λs → Prop) (Lm : Λs → M.LMat)

set_option maxHeartbeats 2000000

private def c1bh_items (k : ℕ) (l : Λs) (κ : Fin k → Fin r) :=
  setHolesF (fun m => if h : m < k then (topC (κ ⟨m,h⟩), fun _ => rowBlock (dir (κ ⟨m,h⟩))) else (1, fun _ => none))
    0 (itemsL l)

private def c1bh_eval (u : List (Fin n)) (k : ℕ) (l : Λs) (κ : Fin k → Fin r) :
    MultilinearMap (RingHom.id L.K) (fun _ : Fin k => M.PRow) M.PRow :=
  if h : guard l ∧ holeCountR (itemsL l) = k then
    (compPL (M := M) (T.word u (leftLift T.σ u ρ)) (Lm l)).compMultilinearMap
      ((c1MapRedS ML T mat A readers hreaders
          (rTree T hreaders act (tailL l) ρ 1 1 c (c1bh_items dir topC itemsL k l κ))).2.domDomCongr
        (finCongr (by rw [c1MapRedS_rTree_fst, c1bh_items, holeCountR_setHolesF, h.2])))
  else 0

private def c1bh_sym [Fintype Λs] (encL : Λs → ℕ) (u : List (Fin n)) (k : ℕ) : List C1SymPiece :=
  (((Finset.univ : Finset (Λs × (Fin k → Fin r))).toList.filter fun p =>
      decide ((c1bh_eval ML T mat A hreaders act dir topC ρ c itemsL tailL guard Lm u k p.1 p.2
        fun j => dir (p.2 j)) ≠ 0)).map fun p =>
    (encL p.1, List.ofFn fun j =>
      ((j : ℕ), (((holeStates T hreaders (tailL p.1) ρ c (c1bh_items dir topC itemsL k p.1 p.2)).getD j none
        |>.getD c : Fin M.blocks) : ℕ), ((p.2 j : Fin r) : ℕ))))

private def c1bh_line [NeZero r] (l : Λs) (cs : ℕ → Fin M.blocks → Fin r) (u : List (Fin n)) (k : ℕ) : Fin r :=
  let κ : Fin k → Fin r := fun j =>
    (c1BuildK T hreaders dir topC ρ c (tailL l) (fun m b => if _ : m < k then cs m b else 0)
      0 (itemsL l)).2.getD j 0
  dirCode L.K dir (c1bh_eval ML T mat A hreaders act dir topC ρ c itemsL tailL guard Lm u k l κ fun j => dir (κ j))

/-- A change of code preserving the port and hole count gives the same table. -/
theorem c1KeySymM_congr_code [Fintype Λs] (encL : Λs → ℕ)
    (l₁ : List (ArrItem n)) (t₁ : List (List (Fin n)))
    (hp : (decodeArr S l₀ t₀).1 = (decodeArr S l₁ t₁).1)
    (hh : (decodeArr S l₀ t₀).2.2.holes = (decodeArr S l₁ t₁).2.2.holes) :
    c1KeySymM ML T mat A hreaders act dir topC ρ c l₀ t₀ itemsL tailL (fun l _ => guard l) Lm encL =
      c1KeySymM ML T mat A hreaders act dir topC ρ c l₁ t₁ itemsL tailL (fun l _ => guard l) Lm encL := by
  exact congrArg₂ (c1bh_sym ML T mat A hreaders act dir topC ρ c itemsL tailL guard Lm encL) hp hh

/-- A change of code preserving the port and hole count gives the same line code. -/
theorem c1ChainLineM_congr_code [NeZero r] (l : Λs) (cs : ℕ → Fin M.blocks → Fin r)
    (l₁ : List (ArrItem n)) (t₁ : List (List (Fin n)))
    (hp : (decodeArr S l₀ t₀).1 = (decodeArr S l₁ t₁).1)
    (hh : (decodeArr S l₀ t₀).2.2.holes = (decodeArr S l₁ t₁).2.2.holes) :
    c1ChainLineM ML T mat A hreaders act dir topC ρ c l₀ t₀ itemsL tailL (fun t _ => guard t) Lm l
      (fun j => cs j.val) =
    c1ChainLineM ML T mat A hreaders act dir topC ρ c l₁ t₁ itemsL tailL (fun t _ => guard t) Lm l
      (fun j => cs j.val) := by
  exact congrArg₂ (c1bh_line ML T mat A hreaders act dir topC ρ c itemsL tailL guard Lm l cs) hp hh

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
  SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
  SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run
  entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run appP appP_run)

variable {n N Dn : ℕ} {P : PlusData} {I : Type} {eI : BitEncoding I}
    {eA : BitEncoding (ArrBItems n N Dn)}
    (entryP : Program I (DiscEntry P) eI (discEntryBits P))
    (aP : Program I (ArrBItems n N Dn) eI eA)

/-- The input can encode a different front for each hole. The path is read from the constructor tags alone. -/
theorem rawC1PathsP_slot_of_paths (y : I) (keys : List (List Step × WrapKey)) (p : Word)
    (lam : Option (Term Letter (Section14Composite.Piece P))) (body : Body Letter (Section14Composite.Piece P)) (pos : List Step)
    (he : entryP.run y = discEntryOf keys (.local p lam body, pos))
    (Cat : PlusCatalogue P) (ws : WordProgram) (lo : Letter → Fin n) (S : CouponSignature n)
    {l : List (ArrItem n)} (ha : aP.run y = itemsClip l)
    (hb : ∀ i ∈ l, i.Bnd N)
    (hl : l.length ≤ Dn)
    (hp : childArmPaths l = childArmPaths (arrBodyItems Cat ws lo body))
    (j : Fin (decodeArr S (arrBodyItems Cat ws lo body) [[]]).2.2.holes) :
    ((rawC1PathsP entryP aP).run y)[j.val]? =
      some (pos ++ (if lam.isSome then Step.compR :: ((bodyDiscPaths body).getD j.val (.bend [], [])).2
        else ((bodyDiscPaths body).getD j.val (.bend [], [])).2)) := by
  rw [rawC1PathsP_local entryP aP y keys p lam body pos he _ ha hb hl, hp, List.getElem?_map,
    (childArr_get Cat ws lo S body j).2]
  rfl

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record

/-- A pointwise recoding of the hole fronts preserves all three structural inputs to
the row calculation. In particular the permutation proof is needed only by the reduced items. -/
theorem c1_recode_structure {n : ℕ} (S : CouponSignature n)
    (f : ArrItem n → ArrItem n)
    (hH : ∀ u v p q, ∃ v' p' q', f (.hole u v p q) = .hole u v' p' q')
    (hL : ∀ ws w, ∃ w', f (.leg ws w) = .leg ws w')
    (l : List (ArrItem n)) (t : List (List (Fin n))) :
    childArmPaths (l.map f) = childArmPaths l ∧
    (decodeArr S (l.map f) t).1 = (decodeArr S l t).1 ∧
    (decodeArr S (l.map f) t).2.2.holes = (decodeArr S l t).2.2.holes := by
  have h : childArmPaths (l.map f) = childArmPaths l ∧
      (decodeArr S (l.map f) t).1 = (decodeArr S l t).1 := by
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons i l ih =>
      cases i with
      | hole u v p q =>
        obtain ⟨_, _, _, hf⟩ := hH u v p q
        simp only [List.map_cons, hf, childArmPaths, decodeArr, sigTensor, ih.1, ih.2, and_self]
      | leg ws w =>
        obtain ⟨_, hf⟩ := hL ws w
        simp only [List.map_cons, hf, childArmPaths, decodeArr, sigTensor, ih.1, ih.2, and_self]
  exact ⟨h.1, h.2, by rw [← childArmPaths_length, h.1, childArmPaths_length S l t]⟩

end SymPlGH.Paper.Section14Record
