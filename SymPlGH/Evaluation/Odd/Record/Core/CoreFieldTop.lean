module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLeafKey

/-!
# The top labels of a node at its shape key

Lemma 14.36 (the directions of a leaf through a finite table), Lemma 14.37.

The letters of the input and output words of a node are read off its shape and the port words of its word nodes
(`inLettersC_eq_of_shape`, `outLettersC_eq_of_shape`), so are the permutations of its words over the untyped word
program (`inPC`, `outPC`), and so its top labels at a right lift and a tuple (`topCL_eq_of_shape`). So the top labels
are a function of the shape key (`topOfKey`, `topCL_eq_topOfKey`), fixed before any word program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken CompressedExpansion WordProgram Word inLettersC outLettersC portWordAt
  length_portWords nWord_eq_of_shape)

section Shape

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The variable kinds of an expression are read off its shape. -/
theorem varKinds_eraseAddr : ∀ c : CExpr R.signature, CExpr.varKinds (CExpr.eraseAddr c) = CExpr.varKinds c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp f g => by simp only [CExpr.eraseAddr, CExpr.varKinds, varKinds_eraseAddr f, varKinds_eraseAddr g]
  | .tensor f g => by simp only [CExpr.eraseAddr, CExpr.varKinds, varKinds_eraseAddr f, varKinds_eraseAddr g]

/-- **Two expressions of one shape have as many variables.** -/
theorem nVars_eq_of_shape {c c' : CExpr R.signature} (h : CExpr.eraseAddr c = CExpr.eraseAddr c') :
    nVars c = nVars c' := by
  unfold nVars
  rw [← varKinds_eraseAddr c, h, varKinds_eraseAddr]

/-- The port words of the two arms of expressions of one shape. -/
theorem portWords_arms {ws ws' : WordProgram} {f g f' g' : CExpr R.signature}
    (h : CExpr.eraseAddr f = CExpr.eraseAddr f')
    (hw : CExpr.portWords ws f ++ CExpr.portWords ws g = CExpr.portWords ws' f' ++ CExpr.portWords ws' g') :
    CExpr.portWords ws f = CExpr.portWords ws' f' ∧ CExpr.portWords ws g = CExpr.portWords ws' g' :=
  List.append_inj hw (by rw [length_portWords, length_portWords, nWord_eq_of_shape h])

variable (X : CompressedExpansion R.signature)

/-- **The letters of the input word are read off the shape and the port words.** -/
theorem inLettersC_eq_of_shape {ws ws' : WordProgram} :
    ∀ c c' : CExpr R.signature, CExpr.eraseAddr c = CExpr.eraseAddr c' →
      CExpr.portWords ws c = CExpr.portWords ws' c' → inLettersC X ws c = inLettersC X ws' c'
  | .comp f g, c', h, hw => by
      cases c' with
      | comp f' g' =>
          simp only [CExpr.eraseAddr, CExpr.comp.injEq] at h
          simp only [CExpr.portWords] at hw
          exact inLettersC_eq_of_shape f f' h.1 (portWords_arms h.1 hw).1
      | _ => simp [CExpr.eraseAddr] at h
  | .tensor f g, c', h, hw => by
      cases c' with
      | tensor f' g' =>
          simp only [CExpr.eraseAddr, CExpr.tensor.injEq] at h
          simp only [CExpr.portWords] at hw
          simp only [inLettersC, inLettersC_eq_of_shape f f' h.1 (portWords_arms h.1 hw).1,
            inLettersC_eq_of_shape g g' h.2 (portWords_arms h.1 hw).2]
      | _ => simp [CExpr.eraseAddr] at h
  | .table l s t, c', h, hw => by
      cases c' with
      | table l' s' t' =>
          simp only [CExpr.portWords, List.cons.injEq, Prod.mk.injEq] at hw
          simp only [inLettersC, hw.1.1]
      | _ => simp [CExpr.eraseAddr] at h
  | .identity q, c', h, hw => by
      cases c' with
      | identity q' =>
          simp only [CExpr.portWords, List.cons.injEq, Prod.mk.injEq] at hw
          simp only [inLettersC, hw.1.1]
      | _ => simp [CExpr.eraseAddr] at h
  | .cup q, c', h, _ => by
      cases c' with
      | cup q' => rfl
      | _ => simp [CExpr.eraseAddr] at h
  | .cap q, c', h, hw => by
      cases c' with
      | cap q' =>
          simp only [CExpr.portWords, List.cons.injEq, Prod.mk.injEq] at hw
          simp only [inLettersC, hw.1.1]
      | _ => simp [CExpr.eraseAddr] at h
  | .occ _, c', h, _ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      subst h
      rfl
  | .read _, c', h, _ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      subst h
      rfl
  | .select _, c', h, _ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      subst h
      rfl

/-- **The letters of the output word are read off the shape and the port words.** -/
theorem outLettersC_eq_of_shape {ws ws' : WordProgram} :
    ∀ c c' : CExpr R.signature, CExpr.eraseAddr c = CExpr.eraseAddr c' →
      CExpr.portWords ws c = CExpr.portWords ws' c' → outLettersC X ws c = outLettersC X ws' c'
  | .comp f g, c', h, hw => by
      cases c' with
      | comp f' g' =>
          simp only [CExpr.eraseAddr, CExpr.comp.injEq] at h
          simp only [CExpr.portWords] at hw
          exact outLettersC_eq_of_shape g g' h.2 (portWords_arms h.1 hw).2
      | _ => simp [CExpr.eraseAddr] at h
  | .tensor f g, c', h, hw => by
      cases c' with
      | tensor f' g' =>
          simp only [CExpr.eraseAddr, CExpr.tensor.injEq] at h
          simp only [CExpr.portWords] at hw
          simp only [outLettersC, outLettersC_eq_of_shape f f' h.1 (portWords_arms h.1 hw).1,
            outLettersC_eq_of_shape g g' h.2 (portWords_arms h.1 hw).2]
      | _ => simp [CExpr.eraseAddr] at h
  | .table l s t, c', h, hw => by
      cases c' with
      | table l' s' t' =>
          simp only [CExpr.portWords, List.cons.injEq, Prod.mk.injEq] at hw
          simp only [outLettersC, hw.1.2]
      | _ => simp [CExpr.eraseAddr] at h
  | .identity q, c', h, hw => by
      cases c' with
      | identity q' =>
          simp only [CExpr.portWords, List.cons.injEq, Prod.mk.injEq] at hw
          simp only [outLettersC, hw.1.1]
      | _ => simp [CExpr.eraseAddr] at h
  | .cup q, c', h, hw => by
      cases c' with
      | cup q' =>
          simp only [CExpr.portWords, List.cons.injEq, Prod.mk.injEq] at hw
          simp only [outLettersC, hw.1.1]
      | _ => simp [CExpr.eraseAddr] at h
  | .cap q, c', h, _ => by
      cases c' with
      | cap q' => rfl
      | _ => simp [CExpr.eraseAddr] at h
  | .occ _, c', h, _ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      subst h
      rfl
  | .read _, c', h, _ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      subst h
      rfl
  | .select _, c', h, _ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      subst h
      rfl

variable {R' : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters R' R.letters H) {RT : RecordDatum L} {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)

/-- **The top labels of a node are read off its shape and the port words**, at the permutations of the words of the
subterms over the word programs. -/
theorem topCL_eq_of_shape {ws ws' : WordProgram} :
    ∀ c c' : CExpr R.signature, CExpr.eraseAddr c = CExpr.eraseAddr c' →
      CExpr.portWords ws c = CExpr.portWords ws' c' → ∀ (y : List (Fin d)) (ρ : H),
      topCL code act (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) c y ρ =
        topCL code act (EvenProg.inPC T X ws') (EvenProg.outPC T X ws') c' y ρ
  | .comp f g, c', h, hw, y, ρ => by
      cases c' with
      | comp f' g' =>
          simp only [CExpr.eraseAddr, CExpr.comp.injEq] at h
          simp only [CExpr.portWords] at hw
          obtain ⟨hf, hg⟩ := portWords_arms h.1 hw
          simp only [topCL, EvenProg.outPC, nVars_eq_of_shape h.1, topCL_eq_of_shape f f' h.1 hf,
            topCL_eq_of_shape g g' h.2 hg, outLettersC_eq_of_shape X f f' h.1 hf,
            outLettersC_eq_of_shape X g g' h.2 hg]
      | _ => simp [CExpr.eraseAddr] at h
  | .tensor f g, c', h, hw, y, ρ => by
      cases c' with
      | tensor f' g' =>
          simp only [CExpr.eraseAddr, CExpr.tensor.injEq] at h
          simp only [CExpr.portWords] at hw
          obtain ⟨hf, hg⟩ := portWords_arms h.1 hw
          simp only [topCL, EvenProg.outPC, EvenProg.inPC, nVars_eq_of_shape h.1, topCL_eq_of_shape f f' h.1 hf,
            topCL_eq_of_shape g g' h.2 hg, outLettersC_eq_of_shape X f f' h.1 hf,
            outLettersC_eq_of_shape X g g' h.2 hg, inLettersC_eq_of_shape X f f' h.1 hf]
      | _ => simp [CExpr.eraseAddr] at h
  | .occ _, c', h, _, y, ρ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      subst h
      rfl
  | .read _, c', h, _, y, ρ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      rfl
  | .select _, c', h, _, y, ρ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      rfl
  | .table _ _ _, c', h, _, y, ρ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      rfl
  | .identity _, c', h, _, y, ρ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      rfl
  | .cup _, c', h, _, y, ρ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      rfl
  | .cap _, c', h, _, y, ρ => by
      cases c' <;> simp [CExpr.eraseAddr] at h
      rfl

open Classical in
/-- **The top labels at a shape key**: those of any expression with that key over any word program. -/
def topOfKey (k : List CToken × List (Word × Word)) (y : List (Fin d)) (ρ : H) : RT.Perms :=
  if h : ∃ p : WordProgram × CExpr R.signature, shapeKey p.1 p.2 = k then
    topCL code act (EvenProg.inPC T X h.choose.1) (EvenProg.outPC T X h.choose.1) h.choose.2 y ρ
  else 1

/-- **The top labels of a node are those at its shape key** (the premise `htop` of the tables of the directions of
the leaves, at the permutations of the words over the untyped word program). -/
theorem topCL_eq_topOfKey (ws : WordProgram) (c : CExpr R.signature) (y : List (Fin d)) (ρ : H) :
    topCL code act (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) c y ρ =
      topOfKey X T code act (shapeKey ws c) y ρ := by
  have h : ∃ p : WordProgram × CExpr R.signature, shapeKey p.1 p.2 = shapeKey ws c := ⟨(ws, c), rfl⟩
  unfold topOfKey
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := shape_of_shapeKey h.choose_spec
  exact (topCL_eq_of_shape X T code act _ _ h1 h2 y ρ).symm

end Shape

end SymPlGH.Evaluation.Odd.Record
