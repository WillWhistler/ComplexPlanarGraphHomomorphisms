module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ConfiguredLegsGrade
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainFamComm
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainFold

/-!
# The grade projectors are read only on `A`

See Lemma 17.27. The grade projectors $P_g$ are
read at the input of the counit, at the sort input of a plain role and at the sort output of a collected block. Each of
these ports carries the letter `A`: the counit and a collected block have the input word `A`, a line swap has no sort
port, and the sort output of a collected block is its last letter `A`. So the family configured by the reader
projectors (`cfgFamily_congr_even`) and the commutation of the family of a collected block with the grade projectors
(`famComm_block_congr_even`) depend on the grade projectors only through their values on `A`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Ordinary
open scoped BigOperators Kronecker

namespace Ribbon

section Even

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) {dim : Fin T.letters → ℕ}
  (Q Q' : ∀ x : Fin T.letters, ℕ → Matrix (Fin (dim x)) (Fin (dim x)) ℂ)

/-- **The projector of one port carrying `A` reads the projectors only on `A`.** -/
theorem posOp_single_even (h : ∀ t, Q (ρ.letter .even) t = Q' (ρ.letter .even) t) (u : List (Fin T.letters))
    (m t : ℕ) (hm : ∀ hm : m < u.length, u[m] = ρ.letter .even) :
    posOp u (PosFam.single m (projAt Q t)) = posOp u (PosFam.single m (projAt Q' t)) := by
  refine posOp_congr_at u fun i hi => ?_
  by_cases him : i = m
  · subst him
    show (if i = i then projAt Q t else 1) u[i] = (if i = i then projAt Q' t else 1) u[i]
    rw [ite_eq_left rfl, ite_eq_left rfl]
    show Q u[i] t = Q' u[i] t
    rw [hm hi]
    exact h t
  · simp [PosFam.single, him]

/-- **The projectors of the sort input of a collected block read the projectors only on `A`.** -/
theorem posOp_blockIn_even (h : ∀ t, Q (ρ.letter .even) t = Q' (ρ.letter .even) t) (bw : W) (tg : ℕ → ℕ) :
    posOp ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block bw))))
        (portProj Q (portReaders (W := W) (CompiledRole.block (N := N) bw).input) tg) =
      posOp ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block bw))))
        (portProj Q' (portReaders (W := W) (CompiledRole.block (N := N) bw).input) tg) := by
  have hu : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.block bw))) =
      [ρ.letter .even] := by
    rw [withReaders_input_coupon, ρ.input_eq]
    rfl
  rw [show portReaders (W := W) (CompiledRole.block (N := N) bw).input = [⟨0, .read .even⟩] from rfl,
    portProj_singleton, portProj_singleton, hu]
  exact posOp_single_even ρ Q Q' h _ 0 _ fun _ => rfl

/-- **The projectors of the sort output of a collected block read the projectors only on `A`**: its sort output is
its last letter. -/
theorem posOp_blockOut_even (h : ∀ t, Q (ρ.letter .even) t = Q' (ρ.letter .even) t) (bw : W) (tg : ℕ → ℕ) :
    posOp ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block bw))))
        (portProj Q (portReaders (W := W) ((CompiledRole.block (N := N) bw).output ρ.words)) tg) =
      posOp ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block bw))))
        (portProj Q' (portReaders (W := W) ((CompiledRole.block (N := N) bw).output ρ.words)) tg) := by
  have hv : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.block bw))) =
      (ρ.words bw).map (fun ℓ => ρ.letter (CompiledLetter.ofLine ℓ)) ++ [ρ.letter .even] := by
    rw [withReaders_output_coupon, ρ.output_eq]
    simp [CompiledRole.output]
  rw [portReaders_block, portProj_singleton, portProj_singleton, hv]
  refine posOp_single_even ρ Q Q' h _ _ _ fun hm => ?_
  simp

end Even

section Proj

variable {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → Lt)
  {A : Type} {inp out : A → List (Fin n)}

/-- **A family between operators by position depends on the operators only through their operators on the words of
the atoms.** -/
theorem projFamily_congr (Fo Fi Fo' Fi' : A → PosFam (pdim Φ σ))
    (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)
    (ho : ∀ k, posOp (out k) (Fo k) = posOp (out k) (Fo' k)) (hi : ∀ k, posOp (inp k) (Fi k) = posOp (inp k) (Fi' k)) :
    projFamily Φ σ Fo Fi Ψ = projFamily Φ σ Fo' Fi' Ψ := by
  funext k a c
  simp only [projFamily, ho k, hi k]

end Proj

section Cfg

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)
  (P Pg Pg' : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)

/-- **The projectors of the input readers of an atom read the grade projectors only on `A`.** -/
theorem posOp_inProj_even (hcov : ∀ c, ρ.coupon (roleOf c) = c)
    (h : ∀ t, Pg (ρ.letter .even) t = Pg' (ρ.letter .even) t) (a : RefAtom (withReaders T.signature)) :
    posOp ((withReaders T.signature).input a.1) (inProj roleOf Φ σL P Pg a) =
      posOp ((withReaders T.signature).input a.1) (inProj roleOf Φ σL P Pg' a) := by
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left c =>
    have hw : (withReaders T.signature).input (Fin.castAdd T.letters c) = (roleOf c).input.map ρ.letter := by
      rw [withReaders_input_coupon]
      conv_lhs => rw [← hcov c]
      exact ρ.input_eq _
    show posOp ((withReaders T.signature).input (Fin.castAdd T.letters c))
        (inProj roleOf Φ σL P Pg (Fin.castAdd T.letters c, r)) =
      posOp ((withReaders T.signature).input (Fin.castAdd T.letters c))
        (inProj roleOf Φ σL P Pg' (Fin.castAdd T.letters c, r))
    rw [hw]
    simp only [inProj, Fin.addCases_left]
    generalize roleOf c = k
    cases k with
    | counit =>
      show posOp _ (portProj Pg [⟨0, .read .even⟩] (refIdxTag r)) =
        posOp _ (portProj Pg' [⟨0, .read .even⟩] (refIdxTag r))
      rw [portProj_singleton, portProj_singleton]
      exact posOp_single_even ρ Pg Pg' h _ 0 _ fun _ => rfl
    | block w =>
      show posOp _ (portProj Pg [⟨0, .read .even⟩] (refIdxTag r)) =
        posOp _ (portProj Pg' [⟨0, .read .even⟩] (refIdxTag r))
      rw [portProj_singleton, portProj_singleton]
      exact posOp_single_even ρ Pg Pg' h _ 0 _ fun _ => rfl
    | _ => rfl
  | right x => simp only [inProj, Fin.addCases_right]

/-- **The projectors of the output readers of an atom never read the grade projectors.** -/
theorem outProj_grade_free (a : RefAtom (withReaders T.signature)) :
    outProj ρ roleOf Φ σL P Pg a = outProj ρ roleOf Φ σL P Pg' a := by
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left c => exact outProj_gradeFree ρ roleOf Φ σL P Pg Pg' c r
  | right x => simp only [outProj, Fin.addCases_right]

/-- **The family configured by the reader projectors reads the grade projectors only on `A`.** -/
theorem cfgFamily_congr_even (hcov : ∀ c, ρ.coupon (roleOf c) = c)
    (h : ∀ t, Pg (ρ.letter .even) t = Pg' (ρ.letter .even) t)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ) :
    cfgFamily ρ roleOf Φ σL P Pg Ψ = cfgFamily ρ roleOf Φ σL P Pg' Ψ :=
  projFamily_congr Φ σL _ _ _ _ Ψ (fun a => by rw [outProj_grade_free ρ roleOf Φ σL P Pg Pg' a])
    (posOp_inProj_even ρ roleOf Φ σL P Pg Pg' hcov h)

/-- **The commutation of the family of a collected block with the grade projectors reads them only on `A`.** -/
theorem famComm_block_congr_even (h : ∀ t, Pg (ρ.letter .even) t = Pg' (ρ.letter .even) t)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ)
    (bw : W) (hc : FamComm ρ Φ σL Pg Ψ (.block bw)) : FamComm ρ Φ σL Pg' Ψ (.block bw) := by
  intro inR tt a c
  have e := hc inR tt a c
  rwa [posOp_blockIn_even ρ Pg Pg' h bw, posOp_blockOut_even ρ Pg Pg' h bw] at e

end Cfg

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
