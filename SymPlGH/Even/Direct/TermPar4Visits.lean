module

public import SymPlGH.Even.Direct.TermPar4Walk
public import SymPlGH.Evaluation.Odd.Record.Row.RowFold

/-!
# Four walk terms keyed jointly at the nodes reached from the root

Lemmas 14.36 and 14.37, at the typed datum, read in the labelled frame of
Lemmas 13.25, 13.27, 13.28 and 14.37.

The walk at the lifts reaches the nodes of the text from the root (`RowVisitsAt`): the arms of the composites off the
island cores, the second on the output of the first, and the arms of the tensor products, the left one on its part of
the input moved by the top label of the right arm. Read at four tuples of labels, the input terms of the nodes reached
from the root are keyed jointly (`Par4`) at the left lifts of their inputs (`par4_rowVisitsAt`), when the root reads the
empty word, the occurrence pairs at the four tuples lie in `Γ` and commute, the frame invariant of the leaves holds at
the root and every leaf keeps four terms keyed jointly, for any representation of the selected words by typed terms
whose moves keep four terms keyed jointly (`Par4SelAlg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Visits

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  {Z : Type} (pv : Z → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : Z → DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hpos : ∀ a, 0 < readers a) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hκ : ∀ i u, TypesNode T lo st tw P i u → TypesNode T lo st tw P i (κ i))
  (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (inProgram outP : CExpr R₀.signature → H) {X : CompressedExpansion R₀.signature}
  (ws : WordProgram)
  (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
  (hleafU : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
    {qs : List ℕ}, CExpr.expandVars X ws c = some (E, qs) → wordPerm T.σ E.1 = wordPerm T.σ E.2.1)
  (carries : Fin R₀.signature.coupons → Bool) (island : CExpr R₀.signature → Bool)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DZ" z => tdReading (D₀ z) loT untyped hcount (fun h => (pv z h).left) P act κ

omit [Fintype H] in
include hτ in
/-- A twist fixes the unit slot permutation. -/
theorem act_unit_of (t : H) : act t 1 = 1 := by
  rw [← actHom_apply hτ.act hτ.mul t 1, map_one]

include hinP houtP hleafU hun hpos hlo hdual hsd hmate hκ hinj hunlo in
/-- **The input terms of the nodes reached from the root, read at four tuples, are keyed jointly**
(Lemmas 13.25, 13.27, 13.28, 14.36 and 14.37): for typed terms whose moves keep four terms keyed jointly
(`Par4SelAlg`), at the left lift of the input of every node reached from the root,
with the expansion of the node, the frame invariant and the commuting occurrence pairs of the root passed along, when
the values of the decorations at the four tuples lie in `Γ`, commute and have the twists `tw`, the root reads the
empty word, the inputs of the nodes have the letters of their input words, and every leaf keeps four terms keyed
jointly
with the outputs on the letters of the output words. -/
theorem par4_rowVisitsAt (𝒜 : Par4SelAlg lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hun) (zs : Fin 4 → Z)
    (hΓ : ∀ w h, pv (zs w) h ∈ Γ) (hpvr : ∀ w h, (pv (zs w) h).right = tw h)
    (hpv4 : ∀ h, Comm4 hτ hq hop fun w => pv (zs w) h)
    (HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (𝒜.A z).Sel → (𝒜.A z).Sel)
    (J : H → CExpr R₀.signature → (Fin 4 → List (Fin d)) → ℕ → Prop)
    (hJc : ∀ (ρ : H) (f g : CExpr R₀.signature) (y : Fin 4 → List (Fin d)) (off : ℕ), J ρ (.comp f g) y off →
      J ρ f (fun w => (y w).take (nVars f)) off ∧ J ρ g (fun w => (y w).drop (nVars f)) (off + nWord f))
    (hJt : ∀ (ρ : H) (f g : CExpr R₀.signature) (y : Fin 4 → List (Fin d)) (off : ℕ), J ρ (.tensor f g) y off →
      J (permLift (outP g) ρ) f (fun w => (y w).take (nVars f)) off ∧
        J ρ g (fun w => (y w).drop (nVars f)) (off + nWord f))
    (hletW : ∀ (s : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws s = some (E, ps) → ∀ (y : Fin 4 → List (Fin d)) (off : ℕ) (ρ : H)
        (σ : (w : Fin 4) → (𝒜.A (zs w)).Sel) (w : Fin 4), J ρ s y off →
        ((𝒜.A (zs w)).den (σ w)).map Sigma.fst = E.1 →
          ((𝒜.A (zs w)).den (outOL code act inProgram outP ws (𝒜.A (zs w)) (HoutL (zs w)) s (y w) off ρ (σ w))).map
            Sigma.fst = E.2.1)
    (hleaf4 : ∀ s : CExpr R₀.signature, IsLeafC s → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws s = some (E, ps) → ∀ (y : Fin 4 → List (Fin d)) (off : ℕ) (ρ : H)
        (σ : (w : Fin 4) → (𝒜.A (zs w)).Sel), J ρ s y off →
        (∀ w, ((𝒜.A (zs w)).den (σ w)).map Sigma.fst = E.1) →
        Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ
          (permLift (inProgram s) ρ) (fun w => pruneSel PT (𝒜.tm (zs w) (σ w))) →
          Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ
            (permLift (outP s) ρ) (fun w => pruneSel PT (𝒜.tm (zs w) (HoutL (zs w) s (y w) off ρ (σ w)))))
    (v₀ : RowVisit R₀.signature H Z (fun z => (𝒜.A z).Sel) d)
    (hE₀ : ∃ E ps, CExpr.expandVars X ws v₀.node = some (E, ps))
    (hJ₀ : J v₀.ρ v₀.node (fun w => v₀.y (zs w)) v₀.off)
    (hO₀ : OccPairs4 hτ Γ hq hop code inProgram outP v₀.node (fun w => v₀.y (zs w)) v₀.ρ)
    (hσ₀ : ∀ w, 𝒜.tm (zs w) (v₀.σ (zs w)) = .lit [])
    (hlet : ∀ (v : RowVisit R₀.signature H Z (fun z => (𝒜.A z).Sel) d) (q : ℕ),
      RowVisitsAt code act inProgram outP ws (fun z => 𝒜.A z) HoutL carries island v₀ v q →
        ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws v.node = some (E, ps) →
          ∀ w, ((𝒜.A (zs w)).den (v.σ (zs w))).map Sigma.fst = E.1) :
    ∀ (v : RowVisit R₀.signature H Z (fun z => (𝒜.A z).Sel) d) (q : ℕ),
      RowVisitsAt code act inProgram outP ws (fun z => 𝒜.A z) HoutL carries island v₀ v q →
        (∃ E ps, CExpr.expandVars X ws v.node = some (E, ps)) ∧ J v.ρ v.node (fun w => v.y (zs w)) v.off ∧
          OccPairs4 hτ Γ hq hop code inProgram outP v.node (fun w => v.y (zs w)) v.ρ ∧
          Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ
            (permLift (inProgram v.node) v.ρ) (fun w => pruneSel PT (𝒜.tm (zs w) (v.σ (zs w)))) := by
  intro v q hv
  induction hv with
  | root =>
      refine ⟨hE₀, hJ₀, hO₀, ?_⟩
      have e : (fun w => pruneSel PT (𝒜.tm (zs w) (v₀.σ (zs w)))) = fun _ => DecoSel.lit [] :=
        funext fun w => by rw [hσ₀ w]; rfl
      rw [e]
      exact Par4.lit (s := fun _ => []) fun _ => rfl
  | @compL v f g q' hv' hn hi ih =>
      obtain ⟨⟨E, ps, hE⟩, hJv, hOv, hPv⟩ := ih
      rw [hn] at hE hJv hOv
      obtain ⟨u, v', w', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
      have e₂ : inProgram (.comp f g) = inProgram f := (hinP _ hE).trans (hinP f hf).symm
      refine ⟨⟨_, _, hf⟩, (hJc _ f g _ _ hJv).1, hOv.1, ?_⟩
      change Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ
        (permLift (inProgram f) v.ρ) (fun w => pruneSel PT (𝒜.tm (zs w) (v.σ (zs w))))
      rw [hn, e₂] at hPv
      exact hPv
  | @compR v f g q' hv' hn hi ih =>
      obtain ⟨⟨E, ps, hE⟩, hJv, hOv, hPv⟩ := ih
      have hletv := hlet v q' hv' hE
      rw [hn] at hE hJv hOv hPv
      have hE' := hE
      obtain ⟨u, v', w', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
      have e₁ : outP f = inProgram g := (houtP f hf).trans (hinP g hg).symm
      have e₂ : inProgram (.comp f g) = inProgram f := (hinP _ hE).trans (hinP f hf).symm
      obtain ⟨hJf, hJg⟩ := hJc _ f g _ _ hJv
      refine ⟨⟨_, _, hg⟩, hJg, hOv.2, ?_⟩
      rw [e₂] at hPv
      have h1 : (⟨1, (permLift (inProgram f) v.ρ)⁻¹ * permLift (inProgram f) v.ρ⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] H) = 1 := by
        rw [inv_mul_cancel]
        rfl
      have hin := 𝒜.move4 zs (fun _ : Fin 4 => (1 : RT.Perms)) _ (permLift (inProgram f) v.ρ) (fun w : Fin 4 => v.σ (zs w))
        hPv (fun _ => by rw [h1]; exact Γ.one_mem) (by rw [h1]; exact comm4_one hτ hq hop hinj)
      have hletin : ∀ w, ((𝒜.A (zs w)).den ((𝒜.A (zs w)).move 1 (permLift (inProgram f) v.ρ) (v.σ (zs w)))).map
          Sigma.fst = u := fun w => by
        rw [(𝒜.A (zs w)).den_move, LiftedLetters.moveSel_one]
        exact hletv w
      have hout := par4_outOL lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hun hlo hdual hmate hunlo hpos hsd
        hκ hinj code inProgram outP ws hinP houtP hleafU 𝒜 zs hΓ hpvr hpv4
        (fun w => HoutL (zs w)) J hJc hJt hletW hleaf4 f hf (fun w => (v.y (zs w)).take (nVars f)) v.off v.ρ
        (fun w => (𝒜.A (zs w)).move 1 (permLift (inProgram f) v.ρ) (v.σ (zs w))) hJf hOv.1 hletin hin
      rw [e₁] at hout
      exact hout
  | @tensorL v f g q' hv' hn ih =>
      obtain ⟨⟨E, ps, hE⟩, hJv, hOv, hPv⟩ := ih
      have hletv := hlet v q' hv' hE
      rw [hn] at hE hJv hOv hPv
      have hE' := hE
      obtain ⟨u, v', u', v'', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
      obtain ⟨hJf, hJg⟩ := hJt _ f g _ _ hJv
      refine ⟨⟨_, _, hf⟩, hJf, hOv.1, ?_⟩
      have e₂ : inProgram (.tensor f g) = inProgram g * inProgram f := by
        rw [hinP _ hE, hinP f hf, hinP g hg]
        exact wordPerm_append T.σ u u'
      set lamL := permLift (inProgram f) (permLift (outP g) v.ρ) with hlamL
      set μ₁ := permLift (inProgram (.tensor f g)) v.ρ with hμ₁
      have htw : lamL⁻¹ * μ₁ = permTwist (inProgram g) (outP g) v.ρ := by
        rw [hlamL, hμ₁, e₂]
        simp only [permTwist, permLift]
        group
      have hOcc := occPairsIn_of_occPairs4 hτ Γ hq hop code inProgram outP g _ v.ρ hOv.2
      have hpair : ∀ w, (⟨topCL code act inProgram outP g ((v.y (zs w)).drop (nVars f)) v.ρ, lamL⁻¹ * μ₁⟩ :
          RT.Perms ⋊[actHom hτ.act hτ.mul] H) ∈ Γ := fun w => by
        rw [htw]
        exact topPair_mem code inProgram outP Γ act ws T.σ (fun _ _ => rfl) hinP houtP hleafU g hg _ v.ρ (hOcc w)
      have hcomm : Comm4 hτ hq hop fun w =>
          (⟨topCL code act inProgram outP g ((v.y (zs w)).drop (nVars f)) v.ρ, lamL⁻¹ * μ₁⟩ :
            RT.Perms ⋊[actHom hτ.act hτ.mul] H) := by
        rw [htw]
        exact topPair_comm4 hτ Γ hq hop code inProgram outP ws hinP houtP hleafU hinj g hg _ v.ρ hOv.2
      have htake := par4_take lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ
        hun hlo hdual hmate hunlo hpos hsd hκ hΓ hpvr hpv4 hinj (inLen ws f) hPv
      have htk : (fun w => pruneSel PT (DecoSel.take PT (DZ (zs w)) (inLen ws f)
          (pruneSel PT (𝒜.tm (zs w) (v.σ (zs w)))))) =
          fun w => pruneSel PT (𝒜.tm (zs w) ((𝒜.A (zs w)).take (inLen ws f) (v.σ (zs w)))) :=
        funext fun w => (𝒜.take_tm (zs w) (inLen ws f) (v.σ (zs w))).symm
      rw [htk] at htake
      have hmove := 𝒜.move4 zs (fun w => topCL code act inProgram outP g ((v.y (zs w)).drop (nVars f)) v.ρ) μ₁ lamL
        (fun w => (𝒜.A (zs w)).take (inLen ws f) (v.σ (zs w))) htake hpair hcomm
      change Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ lamL
        (fun w => pruneSel PT (𝒜.tm (zs w) ((𝒜.A (zs w)).move (topCL code act inProgram outP g ((v.y (zs w)).drop (nVars f))
          v.ρ * act (permTwist (inProgram g) (outP g) v.ρ) 1) lamL ((𝒜.A (zs w)).take (inLen ws f) (v.σ (zs w))))))
      simp only [act_unit_of hτ, mul_one]
      exact hmove
  | @tensorR v f g q' hv' hn ih =>
      obtain ⟨⟨E, ps, hE⟩, hJv, hOv, hPv⟩ := ih
      have hletv := hlet v q' hv' hE
      rw [hn] at hE hJv hOv hPv
      have hE' := hE
      obtain ⟨u, v', u', v'', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
      obtain ⟨hJf, hJg⟩ := hJt _ f g _ _ hJv
      refine ⟨⟨_, _, hg⟩, hJg, hOv.2, ?_⟩
      have e₂ : inProgram (.tensor f g) = inProgram g * inProgram f := by
        rw [hinP _ hE, hinP f hf, hinP g hg]
        exact wordPerm_append T.σ u u'
      have hlen : inLen ws f = u.length := (inLen_spec X ws f hf).symm
      have hdrop := par4_drop lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ
        hun hlo hdual hmate hunlo hpos hsd hκ hΓ hpvr hpv4 hinj (inLen ws f) hPv
      have hdl : selPerm T untyped ((DecoSel.den PT (DZ (zs 0)) (𝒜.tm (zs 0) (v.σ (zs 0)))).take (inLen ws f)) *
          permLift (inProgram (.tensor f g)) v.ρ = permLift (inProgram g) v.ρ := by
        have hfu : inProgram f = wordPerm T.σ u := hinP f hf
        have hσ' : ((𝒜.A (zs 0)).den (v.σ (zs 0))).map Sigma.fst = u ++ u' := hletv 0
        rw [selPerm_eq_map T readers untyped hun, untypeSel_take, List.map_take, ← 𝒜.den_tm, hσ', hlen,
          List.take_left' rfl, ← hfu, e₂]
        simp only [permLift]
        group
      rw [den_pruneSel, hdl] at hdrop
      change Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ
        (permLift (inProgram g) v.ρ) (fun w => pruneSel PT (𝒜.tm (zs w) ((𝒜.A (zs w)).drop (inLen ws f) (v.σ (zs w)))))
      have e₀ : (fun w => pruneSel PT (𝒜.tm (zs w) ((𝒜.A (zs w)).drop (inLen ws f) (v.σ (zs w))))) =
          fun w => pruneSel PT (DecoSel.drop PT (DZ (zs w)) (inLen ws f) (pruneSel PT (𝒜.tm (zs w) (v.σ (zs w))))) :=
        funext fun w => 𝒜.drop_tm (zs w) (inLen ws f) (v.σ (zs w))
      rw [e₀]
      exact hdrop

end Visits

end SymPlGH.Record.Direct
