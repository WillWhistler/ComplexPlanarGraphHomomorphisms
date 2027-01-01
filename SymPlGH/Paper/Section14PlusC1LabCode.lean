module

public import SymPlGH.Paper.Section14PlusC1FillCodeP
public import SymPlGH.Paper.Section14PlusDiscFamilyBankPrefix

/-!
# The code of the labels of a local tensor with readers replaced, as a program (proof of Lemma 14.36)

Replacing the readers at the coordinates `Q` by identities keeps the labels of every node and drops the slot of every
replaced reader, so the code of the labels read down (`dropLab`) is the code of the labels with the letters at the
replaced slots deleted (`dropCodes_eq`), read off the nodes in prefix order (`dropCodesP`). With the program of the
completion of prescribed labels, one program prints the code of the completion read down, for every local label
(`c1LabCodeP`, `c1LabCodeP_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run entProgram
  entProgram_run inProgram inProgram_run zipP zipP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

variable {n : ℕ} {S : CouponSignature n} (N : ℕ) {G : Type} {d : ℕ} {readers : Fin n → ℕ}

/-- The letter at a position kept unless it is the slot of a replaced reader. -/
def dropCodeTok (x : NTok n S.coupons N × Fin d × Bool) : List (Fin d) :=
  match x.1, x.2.2 with
  | .rslot, true => []
  | _, _ => [x.2.1]

/-- **The code with the letters at the slots of the replaced readers deleted.** -/
def dropCodes (nodes : List (NTok n S.coupons N)) (codes : List (Fin d)) (Q : ℕ → Bool) : List (Fin d) :=
  ((codes.zip nodes).mapIdx fun j p => dropCodeTok N (p.2, p.1, Q j)).flatten

theorem dropCodes_eq (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) :
    ∀ (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
      dropCodes N (preN N e) (Expr.encode code hr e ℓ) Q =
        Expr.encode code hr (dropReads Q e) (dropLab Q e ℓ)
  | _, _, _, .coupon _, _ => by simp [dropCodes, preN, Expr.encode, dropCodeTok, dropReads, dropLab]
  | _, _, _, .id w, _ => by
      simp only [dropCodes, preN, Expr.encode, dropReads, dropLab, List.zip_cons_cons, List.zip_nil_left,
        List.mapIdx_cons, List.mapIdx_nil, List.flatten_cons, List.flatten_nil, List.append_nil, dropCodeTok]
      by_cases hw : w.length ≤ N <;> simp [idTok, hw]
  | Q, _, _, .read a, ℓ => by
      show _ = Expr.encode code hr (readOrId (Q 1) a) (readOrIdLab (Q 1) a ℓ)
      cases h : Q 1 <;> simp [dropCodes, preN, Expr.encode, dropCodeTok, h, readOrId, readOrIdLab]
  | Q, _, _, .comp f g, ℓ => by
      have hf := dropCodes_eq code hr (fun i => Q (i + 1)) f ℓ.2.1
      have hg := dropCodes_eq code hr (fun i => Q (i + (1 + Expr.arity f))) g ℓ.2.2
      unfold dropCodes at hf hg ⊢
      change _ = Expr.encode code hr (Expr.comp (dropReads (fun i => Q (i + 1)) f)
        (dropReads (fun i => Q (i + (1 + Expr.arity f))) g))
        (ℓ.1, dropLab (fun i => Q (i + 1)) f ℓ.2.1, dropLab (fun i => Q (i + (1 + Expr.arity f))) g ℓ.2.2)
      simp only [preN, Expr.encode, List.zip_cons_cons, List.mapIdx_cons]
      rw [List.zip_append (by rw [length_preN, Expr.length_encode]), List.mapIdx_append, List.flatten_cons,
        List.flatten_append, List.length_zip, length_preN, Expr.length_encode, Nat.min_self]
      simp only [dropCodeTok, List.singleton_append, List.cons.injEq, true_and]
      rw [← hf, ← hg]
      congr 2
      congr 1; funext j p
      simp only [dropCodeTok]
      rw [show j + Expr.arity f + 1 = j + (1 + Expr.arity f) by omega]
  | Q, _, _, .tensor f g, ℓ => by
      have hf := dropCodes_eq code hr (fun i => Q (i + 1)) f ℓ.2.1
      have hg := dropCodes_eq code hr (fun i => Q (i + (1 + Expr.arity f))) g ℓ.2.2
      unfold dropCodes at hf hg ⊢
      change _ = Expr.encode code hr (Expr.tensor (dropReads (fun i => Q (i + 1)) f)
        (dropReads (fun i => Q (i + (1 + Expr.arity f))) g))
        (ℓ.1, dropLab (fun i => Q (i + 1)) f ℓ.2.1, dropLab (fun i => Q (i + (1 + Expr.arity f))) g ℓ.2.2)
      simp only [preN, Expr.encode, List.zip_cons_cons, List.mapIdx_cons]
      rw [List.zip_append (by rw [length_preN, Expr.length_encode]), List.mapIdx_append, List.flatten_cons,
        List.flatten_append, List.length_zip, length_preN, Expr.length_encode, Nat.min_self]
      simp only [dropCodeTok, List.singleton_append, List.cons.injEq, true_and]
      rw [← hf, ← hg]
      congr 2
      congr 1; funext j p
      simp only [dropCodeTok]
      rw [show j + Expr.arity f + 1 = j + (1 + Expr.arity f) by omega]

variable {I : Type} {eI : BitEncoding I} (nodesP : Program I (List (NTok n S.coupons N)) eI
    (listBitEncoding (ntokBits N (S₀ := S))))
  (codesP : Program I (List (Fin d)) eI (listBitEncoding (finBitEncoding d)))
  (qsP : Program I (List Bool) eI (listBitEncoding BB))

/-- **The code with the letters at the slots of the replaced readers deleted**, as a program, the replaced readers
given by a mask. -/
def dropCodesP : Program I (List (Fin d)) eI (listBitEncoding (finBitEncoding d)) :=
  let E := prodBitEncoding NB (prodBitEncoding (finBitEncoding d) (ntokBits N (S₀ := S)))
  let a := entProgram (eI := eI) E
  let j := (projectFirst NB _).comp a
  let p := (projectSecond NB _).comp a
  let q := getDP j (inProgram (eA := E) qsP) false
  flatMapWithProgram (enumProgram (zipP (.bad : NTok n S.coupons N) codesP nodesP))
    ((ofFiniteDomain (prodBitEncoding (ntokBits N (S₀ := S)) (prodBitEncoding (finBitEncoding d) BB))
      (listBitEncoding (finBitEncoding d)) (dropCodeTok N)).comp
      (((projectSecond _ _).comp p).fanout (((projectFirst _ _).comp p).fanout q)))

theorem dropCodesP_run (x : I) :
    (dropCodesP N nodesP codesP qsP).run x = dropCodes N (nodesP.run x) (codesP.run x) fun j => (qsP.run x).getD j false := by
  simp only [dropCodesP, flatMapWithProgram_run, enumProgram_run, zipP_run, dropCodes, List.flatMap_def,
    List.mapIdx_eq_zipIdx_map, List.map_map, Function.comp_def, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, ofFiniteDomain_run, getDP_run, entProgram_run, inProgram_run,
    List.getD_eq_getElem?_getD]

/-! ## The code of the completion read down, for every local label -/

section LabCode

variable {H : Type} [Group H] [Fintype H] [DecidableEq H] (σ : Fin n → H) [Group G] [Fintype G] [DecidableEq G]
  (code : G ↪ Fin d) (hpos : ∀ a, 0 < readers a) (act : H → G → G) (hr : ∀ a, readers a ≤ d)
  (presP : Program (ℕ × (ℕ × I)) (Option (Fin d)) (prodBitEncoding NB (prodBitEncoding NB eI))
    (optionBitEncoding (finBitEncoding d)))
  (rhoP : Program I H eI (stkBits (α := H)))

/-- **The code of the completion of the prescription of the local label `l`, read down at the mask**, as a program of
the local label and the input. -/
def c1LabCodeP : Program (ℕ × I) (List (Fin d)) (prodBitEncoding NB eI) (listBitEncoding (finBitEncoding d)) :=
  dropCodesP N (inProgram nodesP)
    (fillCodeP N σ code hpos act hr (inProgram nodesP) presP (inProgram rhoP)) (inProgram qsP)

/-- **The program prints the code of the completion of the prescribed labels read down**, for an expression whose
identities are short, when the program of the nodes prints its nodes and the program of the prescriptions the
prescription of the local label `l` at every coordinate. -/
theorem c1LabCodeP_eq (l : ℕ) (y : I) {u v : List (Fin n)} (e : Expr S u v) (hn : Narrow N e)
    (pres : ℕ → Option (Fin d)) (hnodes : nodesP.run y = preN N e) (hpres : ∀ k, presP.run (k, (l, y)) = pres k) :
    (c1LabCodeP N nodesP qsP σ code hpos act hr presP rhoP).run (l, y) =
      Expr.encode code hr (dropReads (fun j => (qsP.run y).getD j false) e)
        (dropLab (fun j => (qsP.run y).getD j false) e (fillL σ code hpos act pres (rhoP.run y) e)) := by
  rw [c1LabCodeP, dropCodesP_run, fillCodeP_eq N σ code hpos act hr (inProgram nodesP) presP (inProgram rhoP) (l, y)
    e hn pres (by rw [inProgram_run]; exact hnodes) hpres]
  simp only [inProgram_run, hnodes]
  exact dropCodes_eq N code hr _ e _

end LabCode

end SymPlGH.Paper.Section14Record
