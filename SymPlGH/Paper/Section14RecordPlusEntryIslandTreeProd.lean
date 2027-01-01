module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandTreeMatch

/-!
# The product node of the tree relation (Lemma 14.37, Section 14.10)

The equality tensor of three legs after two trees side by side matches, as a tree, the split of the enlarged COPY
after the two enlarged trees side by side, when the two pairs match (`treeMatch_prod`): the equality tensor is forced,
the island sites split along the two pairs (`islandSitesU_append`), and the halves are those of the product step
(`halfU_product_rail`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram castSource)
open scoped BigOperators Kronecker

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {X Xe : CompressedExpansion S} {ws ws' : WordProgram} {fc : Fin S.coupons → Bool} {c₁ : Fin d} {aV a : Fin n}
  {R : ∀ v : List (Fin n), WordIdx dim v → WordIdx dim ([aV] ++ (v ++ [a])) → 𝕜} {cp : Expr S [aV] [a]}

theorem length_readoutUnits_off (fc : Fin S.coupons → Bool) (k : ℕ) (U : List (WrapUnit S)) :
    (readoutUnits fc k U).length = (readoutUnits fc 0 U).length := by
  have h := readoutUnits_shift fc k 0 U
  rw [Nat.zero_add] at h
  rw [h, List.length_map]

theorem treeMatch_prod (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (hσv : σ aV = 1) (hσa : σ a = 1) {Fa Fb ea eb : CExpr S} (dupC : CExpr S) (Edup : OExpr S [a] [a, a]) (pd : ℕ)
    (hdupX : CExpr.expandVars X ws dupC = some (⟨[a], [a, a], Edup⟩, [pd]))
    (ud : WrapUnit S) (hdupU : wrapUnits dupC = [ud]) (hfd : fc ud.1 = true) (hnd : ud.nVars = 1)
    (hdupZ : ∀ (ρ : H) (t : Fin d), t ≠ c₁ → liftSum A dim σ P mat Pi readers Θ code hr ρ Edup [pd] [t] = 0)
    (hdupE : ∀ ρ : H, liftSum A dim σ P mat Pi readers Θ code hr ρ Edup [pd] [c₁] =
      liftSum A dim σ P mat Pi readers Θ code hr ρ Edup [] [])
    (l : ℕ) (pl ql : ℕ × Bool) (Edp : OExpr S [aV, aV, a] ([aV, aV, a] ++ [aV, aV, a]))
    (hdpX : CExpr.expandVars Xe ws' (.table l pl ql) = some (⟨[aV, aV, a], [aV, aV, a] ++ [aV, aV, a], Edp⟩, []))
    (e : WordIdx dim [a] ≃ WordIdx dim [aV]) (copy : WordIdx dim [aV] → WordIdx dim [aV] → WordIdx dim [aV] → 𝕜)
    (hdp : ∀ (m : WordIdx dim ([aV, aV, a] ++ [aV, aV, a])) (z : WordIdx dim [aV, aV, a]),
      Expr.value dim mat Edp m z =
        (if railLegV aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1 = railLegV aV a z ∧
            e (railLegA aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1) =
              railLegV aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2 ∧
            railLegA aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2 = railLegA aV a z then 1 else 0) *
          copy (railLegC aV a z) (railLegC aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).1)
            (railLegC aV a (appendEquiv dim [aV, aV, a] [aV, aV, a] m).2))
    (hcopy : ∀ (b : WordIdx dim ([a] ++ [a])) (c : WordIdx dim [aV]),
      ∑ m₁, ∑ m₂, Expr.value dim mat cp (appendEquiv dim [a] [a] b).1 m₁ *
          Expr.value dim mat cp (appendEquiv dim [a] [a] b).2 m₂ * copy c m₁ m₂ =
        ∑ c', Expr.value dim mat Edup b c' * Expr.value dim mat cp c' c)
    (hJ : ∀ (Ua Ub : List (Fin n)) (o : WordIdx dim (Ua ++ Ub)) (X : WordIdx dim ([aV] ++ ((Ua ++ Ub) ++ [a]))),
      R (Ua ++ Ub) o X = ∑ x : WordIdx dim ([aV] ++ (Ua ++ [a])), ∑ x' : WordIdx dim ([aV] ++ (Ub ++ [a])),
        R Ua (appendEquiv dim Ua Ub o).1 x * R Ub (appendEquiv dim Ua Ub o).2 x' *
          (if X = (appendEquiv dim [aV] ((Ua ++ Ub) ++ [a])).symm ((appendEquiv dim [aV] (Ua ++ [a]) x).1,
                (appendEquiv dim (Ua ++ Ub) [a]).symm ((appendEquiv dim Ua Ub).symm
                  ((appendEquiv dim Ua [a] (appendEquiv dim [aV] (Ua ++ [a]) x).2).1,
                    (appendEquiv dim Ub [a] (appendEquiv dim [aV] (Ub ++ [a]) x').2).1),
                  (appendEquiv dim Ub [a] (appendEquiv dim [aV] (Ub ++ [a]) x').2).2)) ∧
              e (appendEquiv dim Ua [a] (appendEquiv dim [aV] (Ua ++ [a]) x).2).2 =
                (appendEquiv dim [aV] (Ub ++ [a]) x').1 then 1 else 0))
    (hbond : ∀ (l : H) (t s₂ : Λ) (k : WordIdx dim [a]) (k' : WordIdx dim [aV]),
      ∑ m, ∑ s, (wordPassageAt σ P [a] l).cinv (t, k) (m, s) * (wordPassageAt σ P [aV] l).cinv (s, k') (e m, s₂) =
        if t = s₂ ∧ e k = k' then 1 else 0)
    (hA : TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp Fa ea)
    (hB : TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp Fb eb) :
    TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp (.comp dupC (.tensor Fa Fb))
      (.comp (.table l pl ql) (.tensor ea eb)) := by
  intro u v E ps hE
  obtain ⟨u₀, v₀, w₀, e₁, e₂, p₁, p₂, he₁, he₂, hEq, rfl⟩ := expandVars_comp_inv hE
  rw [hdupX] at he₁
  simp only [Option.some.injEq, Prod.mk.injEq] at he₁
  obtain ⟨hs, rfl⟩ := he₁
  cases hs
  obtain ⟨u₁, v₁, u₂, v₂, Ea, Eb, pa, pb, ha, hb, hEq₂, rfl⟩ := expandVars_tensor_inv he₂
  obtain ⟨hu₁, Ea', pa', ha', hlsa, hlfa, hbda, hrda, Ha⟩ := hA Ea pa ha
  obtain ⟨hu₂, Eb', pb', hb', hlsb, hlfb, hbdb, hrdb, Hb⟩ := hB Eb pb hb
  subst hu₁ hu₂
  cases hEq₂
  cases hEq
  refine ⟨rfl, _, _, expandVars_comp_eq hdpX (expandVars_tensor_eq ha' hb'), ?_⟩
  have hW : wrapUnits (CExpr.comp dupC (.tensor Fa Fb)) = [ud] ++ (wrapUnits Fa ++ wrapUnits Fb) := by
    simp [wrapUnits, hdupU]
  have hD : decoderUnits (CExpr.comp (.table l pl ql) (.tensor ea eb)) = [] ++ (decoderUnits ea ++ decoderUnits eb) := by
    simp [decoderUnits]
  have hR1 : (readoutUnits fc 0 [ud]).length = ([] : List (Fin S.coupons × ℕ)).length := by
    simp [readoutUnits, hfd]
  have hU1 : islandSitesU fc c₁ [ud] [] = ([], [some c₁]) := by
    have h0 : ud.2.1.count true = 0 ∧ ud.2.2.count true = 0 := by
      simp only [WrapUnit.nVars] at hnd; omega
    simp [islandSitesU, unitsForced, hfd, h0.1, h0.2]
  have hS : islandSites fc c₁ (CExpr.comp dupC (.tensor Fa Fb)) (CExpr.comp (.table l pl ql) (.tensor ea eb)) =
      catSites ([], [some c₁]) (catSites (islandSites fc c₁ Fa ea) (islandSites fc c₁ Fb eb)) := by
    rw [islandSites_eq_U, hW, hD, islandSitesU_append _ _ _ _ _ _ hR1, hU1,
      islandSitesU_append _ _ _ _ _ _ hrda]
    rfl
  have hRo : (readoutUnits fc 0 (wrapUnits (CExpr.comp dupC (.tensor Fa Fb)))).length =
      (readoutUnits fc 0 (wrapUnits Fa)).length + (readoutUnits fc 0 (wrapUnits Fb)).length := by
    rw [hW, readoutUnits_append, readoutUnits_append, List.length_append, List.length_append,
      length_readoutUnits_off fc _ (wrapUnits Fa), length_readoutUnits_off fc _ (wrapUnits Fb)]
    simp [readoutUnits, hfd]
  rw [hS]
  generalize islandSites fc c₁ Fa ea = sA at hlsa hlfa hbda Ha
  generalize islandSites fc c₁ Fb eb = sB at hlsb hlfb hbdb Hb
  obtain ⟨sa, fa⟩ := sA
  obtain ⟨sb, fb⟩ := sB
  simp only at hlsa hlfa hbda Ha hlsb hlfb hbdb Hb
  simp only [catSites, List.nil_append, List.length_append, List.length_map, List.length_cons, List.length_nil,
    shiftSrc, hlsa, hlsb, hlfa, hlfb]
  have bpa := (CExpr.expandVars_spec X ws Fa ha).2
  have bpb := (CExpr.expandVars_spec X ws Fb hb).2
  have bpa' := (CExpr.expandVars_spec Xe ws' ea ha').2
  have bpb' := (CExpr.expandVars_spec Xe ws' eb hb').2
  simp only at bpa bpb bpa' bpb'
  refine ⟨by omega, trivial, ?_, ?_, ?_⟩
  · intro s hs i hi
    simp only [List.map_append, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨s₀, hs₀, rfl⟩ | ⟨s₀, ⟨s₁, hs₁, rfl⟩, rfl⟩
    · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
      have := hbda s₀ hs₀ i₀ hi₀; omega
    · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
      obtain ⟨i₁, hi₁, rfl⟩ := Option.mem_map.mp hi₀
      have := hbdb s₁ hs₁ i₁ hi₁; omega
  · rw [hRo, hD, hrda, hrdb]; simp
  intro y hy
  obtain ⟨t, y', rfl⟩ : ∃ t y', y = t :: y' := by
    cases y with
    | nil => exact absurd hy (by simp; omega)
    | cons t y' => exact ⟨t, y', rfl⟩
  obtain ⟨ya, yb, rfl, hya⟩ : ∃ ya yb, y' = ya ++ yb ∧ ya.length = pa.length :=
    ⟨y'.take pa.length, y'.drop pa.length, (List.take_append_drop _ _).symm, by
      simp only [List.length_take]; simp only [List.length_cons] at hy; omega⟩
  have hyb : yb.length = pb.length := by simp only [List.length_cons, List.length_append] at hy; omega
  have hok : ForcedOK ([some c₁] ++ (fa ++ fb)) (t :: (ya ++ yb)) ↔
      t = c₁ ∧ ForcedOK fa ya ∧ ForcedOK fb yb := by
    rw [show t :: (ya ++ yb) = [t] ++ (ya ++ yb) from rfl, forcedOK_append_iff rfl,
      forcedOK_append_iff (by omega)]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨by simpa using h₁ 0 c₁ rfl, h₂, h₃⟩
    · rintro ⟨rfl, h₂, h₃⟩
      refine ⟨fun i c hi => ?_, h₂, h₃⟩
      cases i with
      | zero => simpa using hi
      | succ i => simp at hi
  have bD1 : ∀ p ∈ ([pd] : List ℕ), p < Expr.arity Edup := by
    have := (CExpr.expandVars_spec X ws dupC hdupX).2
    simpa using this
  have hTake : (t :: (ya ++ yb)).take ([pd] : List ℕ).length = [t] := by simp
  have hDrop : (t :: (ya ++ yb)).drop ([pd] : List ℕ).length = ya ++ yb := by simp
  have hta : (ya ++ yb).take pa.length = ya := by rw [← hya, List.take_left]
  have hdr : (ya ++ yb).drop pa.length = yb := by rw [← hya, List.drop_left]
  constructor
  · intro hno ρ
    rw [hok] at hno
    by_cases ht : t = c₁
    · refine halfU_comp_eq_zero_right complete Edup _ bD1 ?_
      rw [hDrop]
      refine liftU_tensor_eq_zero complete Ea Eb bpa ?_
      rw [hta, hdr]
      by_cases hfa : ForcedOK fa ya
      · have hfb : ¬ ForcedOK fb yb := fun hfb => hno ⟨ht, hfa, hfb⟩
        exact Or.inr (liftU_eq_zero_of_halfU ((Hb yb hyb).1 hfb ρ))
      · exact Or.inl (liftU_eq_zero_of_halfU ((Ha ya hya).1 hfa _))
    · refine halfU_comp_eq_zero_left complete Edup _ bD1 ?_
      rw [hTake]
      refine halfU_eq_zero_of_liftU ?_
      simp only [liftU, hdupZ ρ t ht]
      ext p q
      simp [atUnit]
  · intro hyes ρ
    obtain ⟨ht, hfa, hfb⟩ := hok.mp hyes
    subst t
    have hsrc : List.map (Option.map fun x => x + (0 + 1)) (sa ++ List.map (Option.map fun x => x + pa.length) sb) =
        shiftSrc [c₁].length (sa ++ shiftSrc ya.length sb) := by
      simp only [shiftSrc, List.length_singleton, Nat.zero_add, hya]
    rw [hsrc]
    have hbsa : ∀ s ∈ sa, ∀ i ∈ s, i < ya.length := fun s hs i hi => hya ▸ hbda s hs i hi
    have hkv : keptVals (shiftSrc [c₁].length (sa ++ shiftSrc ya.length sb)) (c₁ :: (ya ++ yb)) =
        keptVals sa ya ++ keptVals sb yb := by
      rw [show c₁ :: (ya ++ yb) = [c₁] ++ (ya ++ yb) from rfl, keptVals_append_right]
      unfold keptVals
      rw [List.filterMap_append]
      have h1 := keptVals_append_left (y₂ := yb) hbsa
      have h2 := keptVals_append_right (src := sb) (y₁ := ya) (y₂ := yb)
      unfold keptVals at h1 h2
      rw [h1, h2]
    have hkp : keptPos (shiftSrc [c₁].length (sa ++ shiftSrc ya.length sb))
        (List.map (fun x => x + 1) [] ++ List.map (fun x => x + (1 + Expr.arity Edp))
          (List.map (fun x => x + 1) pa' ++ List.map (fun x => x + (1 + Expr.arity Ea')) pb')) =
        List.map (fun x => x + 1) [] ++ List.map (fun x => x + (1 + Expr.arity Edp))
          (List.map (fun x => x + 1) (keptPos sa pa') ++
            List.map (fun x => x + (1 + Expr.arity Ea')) (keptPos sb pb')) := by
      simp only [List.map_nil, List.nil_append]
      rw [keptPos_shift, keptPos_map, keptPos_append (by simp [hlsa]), keptPos_shift, keptPos_map, keptPos_map]
    rw [hkv, hkp]
    have hle : LiftEq A dim σ P mat Pi readers Θ code hr (Expr.comp Edup (Expr.tensor Ea Eb))
        (List.map (fun x => x + 1) [pd] ++ List.map (fun x => x + (1 + Expr.arity Edup))
          (List.map (fun x => x + 1) pa ++ List.map (fun x => x + (1 + Expr.arity Ea)) pb)) ([c₁] ++ (ya ++ yb))
        (Expr.comp Edup (Expr.tensor Ea Eb))
        (List.map (fun x => x + 1) [] ++ List.map (fun x => x + (1 + Expr.arity Edup))
          (List.map (fun x => x + 1) pa ++ List.map (fun x => x + (1 + Expr.arity Ea)) pb)) ([] ++ (ya ++ yb)) :=
      LiftEq.comp complete bD1 (by simp) rfl rfl hdupE (LiftEq.refl _ _ _)
    have hpub : halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ) (Expr.comp Edup (Expr.tensor Ea Eb))
        (List.map (fun x => x + 1) [pd] ++ List.map (fun x => x + (1 + Expr.arity Edup))
          (List.map (fun x => x + 1) pa ++ List.map (fun x => x + (1 + Expr.arity Ea)) pb)) (c₁ :: (ya ++ yb)) =
        halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ) (Expr.comp Edup (Expr.tensor Ea Eb))
          (nilCompMarks (List.map (fun x => x + 1) pa ++ List.map (fun x => x + (1 + Expr.arity Ea)) pb) Edup)
          (ya ++ yb) := by
      simp only [halfU, liftU]
      rw [show c₁ :: (ya ++ yb) = [c₁] ++ (ya ++ yb) from rfl, hle]
      rfl
    have hlva : (keptVals sa ya).length = (keptPos sa pa').length := length_keptVals hlsa hbsa
    have bka : ∀ p ∈ keptPos sa pa', p < Expr.arity Ea' := fun p hp => bpa' p (keptPos_sub sa pa' p hp)
    refine (halfU_product_rail complete readers_complete aV a hσv hσa e Ea Eb bpa bpb hya hyb Ea' Eb' bka hlva cp
      Edup Edp (R v₁) (R v₂) (R (v₁ ++ v₂)) copy hdp hcopy (hJ v₁ v₂) hbond
      (fun ρ' => (Ha ya hya).2 hfa ρ') (fun ρ' => (Hb yb hyb).2 hfb ρ') ρ).trans ?_
    exact congrArg _ hpub.symm

end SymPlGH.Paper.Section14Record
