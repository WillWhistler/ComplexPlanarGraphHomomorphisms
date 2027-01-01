module

public import SymPlGH.Paper.Section14PlusDiscFamilyInsAgree

/-! # Unit factors in the agreement for insertion in a front -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
    {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
    {X : CompressedExpansion R₀.signature} {ws : WordProgram} {f g : CExpr R₀.signature}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐢" => inPC T X ws
local notation "𝐨" => outPC T X ws
local notation "𝐡" => InsAgree T code act X ws

/-- Two pieces without inputs or variables agree when their output permutations agree. -/
theorem InsAgree.none (hact : ∀ t, act t 1 = 1)
    (hif : inLettersC X ws f = []) (hig : inLettersC X ws g = []) (ho : 𝐨 f = 𝐨 g)
    (hvf : f.varKinds = []) (hvg : g.varKinds = []) (hf : Occless f) (hg : Occless g) : 𝐡 f g where
  input := hif.trans hig.symm
  output := ho
  vars := hvf.trans hvg.symm
  top y l := by
    rw [topCL_eq_one_of_labelsOne hact _ _ _ (labelsOne_of_occless code f _ hf),
      topCL_eq_one_of_labelsOne hact _ _ _ (labelsOne_of_occless code g _ hg)]
  src _ _ _ j hj := by
    rw [← length_inLettersC X, hif, List.length_nil] at hj
    exact (Nat.not_lt_zero j hj).elim

/-- A left factor with no inputs shifts neither variables nor input positions. -/
theorem InsAgree.unitL (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hi : inLettersC X ws g = []) (ho : 𝐨 g = 1) (hv : g.varKinds = []) (hg : Occless g) :
    𝐡 f (.tensor g f) where
  input := by rw [inLettersC, hi, List.nil_append]
  output := by rw [outPC_tensor, ho, mul_one]
  vars := by rw [CExpr.varKinds, hv, List.nil_append]
  top y l := by
    have hio : 𝐢 g = 𝐨 g := by rw [inPC, hi, ho]; rfl
    rw [topCL_tensor_occlessL hact hone g f hg hio]
    simp [nVars, CExpr.varKinds, hv]
  src l vb y j _ := by
    have hz : inLen ws g = 0 := by rw [← length_inLettersC X, hi]; rfl
    rw [srcMoves_tensor_right l g f vb y (by rw [hz]; exact Nat.zero_le j), hz]
    simp [nVars, hv]

/-- A right factor with output permutation one preserves the lift at the left input. -/
theorem InsAgree.unitR (hact : ∀ t, act t 1 = 1) (_hone : ∀ a, act 1 a = a)
    (hi : inLettersC X ws g = []) (ho : 𝐨 g = 1) (hv : g.varKinds = []) (hg : Occless g) :
    𝐡 f (.tensor f g) where
  input := by rw [inLettersC, hi, List.append_nil]
  output := by rw [outPC_tensor, ho, one_mul]
  vars := by rw [CExpr.varKinds, hv, List.append_nil]
  top y l := by
    rw [topCL_tensor_occlessR hact f g hg, ho]
    simp [nVars, CExpr.varKinds, hv, permLift, List.take_take]
  src l vb y j hj := by
    rw [movesPerm_srcMoves_tensor T code act (𝐢) (𝐨) X ws l f g vb y j hj,
      armMove_occFree T code act (𝐢) (𝐨) X ws hact f g hg.occFree, ho]
    simp [permLift]


end SymPlGH.Paper.Section14Record
