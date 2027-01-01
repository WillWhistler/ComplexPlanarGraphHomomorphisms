module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardExch
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardCounit

/-!
# The steps of the ports of every guarded role

Lemma 17.27 (the counit), Section 17.

When the coordinates carry their tags (`TagCoords`), the lines step by their steps (`LineDims`) and the grade projectors
of `A` step the labels of the coordinates in their supports by the tags (`hPgS`), a tuple in the support of the
projectors of the input ports of a guarded role steps its labels as the law of the role prescribes on its input
(`guard_hin`), and likewise on its output (`guard_hout`): the shapes of the words of the roles (`hin_one`, …,
`hout_zero`) at the projectors of their ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Steps

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) {trXL : Bool → J₀ → J₀ → G}
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader}
  {σ' : Fin T.letters → ι}
  {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)

/-- **A tuple in the supports of the projectors of the input ports of a guarded role steps its labels as the law of
the role prescribes on its input.** -/
theorem guard_hin (hinj : ∀ k, roleOf (ρ.coupon k) = k) (hL : LineDims ρ lineR Φ (someL σ'))
    (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (hPgS : ∀ v s, InSupp (Pg (ρ.letter .even) v) s →
      (coordLabels Φ (someL σ') (ρ.letter .even) s).2 = tagTr v • (coordLabels Φ (someL σ') (ρ.letter .even) s).1)
    (k : CompiledRole N W) (hk : isGuardedRole k = true) (τ : Config d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (hfit : LabelsFit Φ (someL σ') _ p i)
    (hne : InSupp (posOp _ (inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ))
      (ptAt Φ (someL σ') Pg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon k), refs₀))) i) :
    StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).1 (lab p) := by
  cases k with
  | root => exact absurd hk (by simp [isGuardedRole])
  | swap _ _ => exact absurd hk (by simp [isGuardedRole])
  | block _ => exact absurd hk (by simp [isGuardedRole])
  | copy =>
    exact hin_one ρ roleOf tagTr lineR Pt Pg TC .copy _ (isSortT_even ρ) (copy_input ρ _ rfl) τ
      (congrArg Prod.fst (copy_cs ρ tagTr lineR τ)) (inPort_first ρ roleOf Pt Pg hinj _ (Or.inl rfl) τ) p i hfit hne
  | counit =>
    exact counit_hin ρ roleOf tagTr lineR Pt Pg hinj hPgS τ p i hfit hne
  | split b =>
    exact hin_one ρ roleOf tagTr lineR Pt Pg TC (.split b) _ (isSortT_odd ρ b) (split_input ρ b) τ
      (congrArg Prod.fst (split_cs ρ tagTr lineR b τ))
      (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) τ) p i hfit hne
  | cup b =>
    exact hin_one ρ roleOf tagTr lineR Pt Pg TC (.cup b) _ (isSortT_even ρ) (cup_input ρ b) τ
      (congrArg Prod.fst (cup_cs ρ tagTr lineR b τ))
      (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))) τ) p i hfit hne
  | cap b =>
    exact hin_two ρ roleOf tagTr lineR Pt Pg TC (.cap b) _ _ (isSortT_odd ρ b) (isSortT_odd ρ (!b))
      (cap_input ρ b) τ (congrArg Prod.fst (cap_cs ρ tagTr lineR b τ))
      (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩)))) τ)
      (cap_inPort₁ ρ roleOf Pt Pg hinj b τ) p i hfit hne
  | edge b =>
    exact hin_one ρ roleOf tagTr lineR Pt Pg TC (.edge b) _ (isSortT_odd ρ b) (edge_input ρ b) τ
      (congrArg Prod.fst (edge_cs ρ tagTr lineR b τ))
      (inPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, rfl⟩)))) τ) p i hfit hne
  | evenField r =>
    exact hin_line ρ roleOf tagTr lineR Pt Pg hL TC (.evenField r) (r, false) _ (isSortT_even ρ)
      (evenField_input ρ r) τ (congrArg Prod.fst (evenField_cs ρ tagTr lineR r τ))
      (inPort_line ρ roleOf Pt Pg hinj _ (Or.inl ⟨r, rfl⟩) τ) p i hfit hne
  | oddField r b =>
    exact hin_line ρ roleOf tagTr lineR Pt Pg hL TC (.oddField r b) (r, !b) _ (isSortT_even ρ)
      (oddField_input ρ r b) τ (congrArg Prod.fst (oddField_cs ρ tagTr lineR r b τ))
      (inPort_line ρ roleOf Pt Pg hinj _ (Or.inr (Or.inl ⟨r, b, rfl⟩)) τ) p i hfit hne
  | oddLeaf r b =>
    exact hin_line ρ roleOf tagTr lineR Pt Pg hL TC (.oddLeaf r b) (r, b) _ (isSortT_odd ρ b)
      (oddLeaf_input ρ r b) τ (congrArg Prod.fst (oddLeaf_cs ρ tagTr lineR r b τ))
      (inPort_line ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr ⟨r, b, rfl⟩)) τ) p i hfit hne
  | exch ℓ b =>
    exact hin_line ρ roleOf tagTr lineR Pt Pg hL TC (.exch ℓ b) ℓ _ (isSortT_odd ρ b) (exch_input ρ ℓ b) τ
      (congrArg Prod.fst (exch_cs ρ tagTr lineR ℓ b τ)) (exch_inPort ρ roleOf Pt Pg hinj ℓ b τ) p i hfit hne

/-- **A tuple in the supports of the projectors of the output ports of a guarded role steps its labels as the law of
the role prescribes on its output.** -/
theorem guard_hout (hinj : ∀ k, roleOf (ρ.coupon k) = k) (hL : LineDims ρ lineR Φ (someL σ'))
    (TC : TagCoords ρ tagTr trXL Fr tup Pt)
    (k : CompiledRole N W) (hk : isGuardedRole k = true) (τ : Config d)
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hfit : LabelsFit Φ (someL σ') _ q o)
    (hne : InSupp (posOp _ (outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ))
      (ptAt Φ (someL σ') Pg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon k), refs₀))) o) :
    StepsOK (roleCs lineR (tagSteps tagTr) ρ.words k τ).2 (lab q) := by
  cases k with
  | root => exact absurd hk (by simp [isGuardedRole])
  | swap _ _ => exact absurd hk (by simp [isGuardedRole])
  | block _ => exact absurd hk (by simp [isGuardedRole])
  | copy =>
    exact hout_two ρ roleOf tagTr lineR Pt Pg TC .copy _ _ (isSortT_even ρ) (isSortT_even ρ)
      (copy_output ρ _ rfl) τ (congrArg Prod.snd (copy_cs ρ tagTr lineR τ))
      (outPort_first ρ roleOf Pt Pg hinj _ (Or.inl rfl) τ) (outPort_second ρ roleOf Pt Pg hinj _ (Or.inl rfl) τ)
      q o hfit hne
  | counit =>
    exact hout_zero ρ tagTr lineR .counit τ (congrArg Prod.snd (counit_cs ρ tagTr lineR τ)) q
  | split b =>
    exact hout_two ρ roleOf tagTr lineR Pt Pg TC (.split b) _ _ (isSortT_odd ρ b) (isSortT_even ρ)
      (split_output ρ b) τ (congrArg Prod.snd (split_cs ρ tagTr lineR b τ))
      (outPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) τ)
      (outPort_second ρ roleOf Pt Pg hinj _ (Or.inr (Or.inl ⟨b, rfl⟩)) τ) q o hfit hne
  | cup b =>
    exact hout_two ρ roleOf tagTr lineR Pt Pg TC (.cup b) _ _ (isSortT_odd ρ b) (isSortT_odd ρ (!b))
      (cup_output ρ b) τ (congrArg Prod.snd (cup_cs ρ tagTr lineR b τ))
      (outPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))) τ)
      (outPort_second ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr ⟨b, rfl⟩)) τ) q o hfit hne
  | cap b =>
    exact hout_zero ρ tagTr lineR (.cap b) τ (congrArg Prod.snd (cap_cs ρ tagTr lineR b τ)) q
  | edge b =>
    exact hout_one ρ roleOf tagTr lineR Pt Pg TC (.edge b) _ (isSortT_odd ρ b) (edge_output ρ b) τ
      (congrArg Prod.snd (edge_cs ρ tagTr lineR b τ))
      (outPort_first ρ roleOf Pt Pg hinj _ (Or.inr (Or.inr (Or.inr ⟨b, rfl⟩))) τ) q o hfit hne
  | evenField r =>
    exact hout_one ρ roleOf tagTr lineR Pt Pg TC (.evenField r) _ (isSortT_even ρ) (evenField_output ρ r) τ
      (congrArg Prod.snd (evenField_cs ρ tagTr lineR r τ)) (outPort_field ρ roleOf Pt Pg hinj _ (Or.inl ⟨r, rfl⟩) τ)
      q o hfit hne
  | oddField r b =>
    exact hout_one ρ roleOf tagTr lineR Pt Pg TC (.oddField r b) _ (isSortT_odd ρ b) (oddField_output ρ r b) τ
      (congrArg Prod.snd (oddField_cs ρ tagTr lineR r b τ))
      (outPort_field ρ roleOf Pt Pg hinj _ (Or.inr ⟨r, b, rfl⟩) τ) q o hfit hne
  | oddLeaf r b =>
    exact hout_zero ρ tagTr lineR (.oddLeaf r b) τ (congrArg Prod.snd (oddLeaf_cs ρ tagTr lineR r b τ)) q
  | exch ℓ b =>
    exact hout_letter_line ρ roleOf tagTr lineR Pt Pg hL TC (.exch ℓ b) ℓ _ (isSortT_odd ρ b)
      (exch_output ρ ℓ b) τ (congrArg Prod.snd (exch_cs ρ tagTr lineR ℓ b τ))
      (exch_outPort ρ roleOf Pt Pg hinj ℓ b τ) q o hfit hne

end Steps

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
