module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandTreeStrip
public import SymPlGH.Paper.Section14RecordPlusEntryIslandRootRail
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeIslandRoot

/-!
# The rest of a detached tree against the rest of its island core (Lemma 14.37, Section 14.10)

After its inclusion, a detached tree of `D⁺` is the equality tensor of one leg followed by its tree, between the
identities of the two colour wires, followed by its rail (the crossing of the colour wire with its string and the
equality tensor of two legs); after the closure, its island core is the unit of the enlarged COPY followed by the
enlarged tree. When the tree and the enlarged tree match as trees, the two rests match on their island sites
(`matchAt_islandRest_of_tree`): the equality tensors of one and two legs are forced, the half of the rest is that of
the root step (`halfU_root_rail`), and both rests have the unit form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram castSource portWordAt)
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

theorem unitsForced_forced_single (fc : Fin S.coupons → Bool) (c₁ : Fin d) (u : WrapUnit S) (hf : fc u.1 = true)
    (hn : u.nVars = 1) : unitsForced fc c₁ [u] = [some c₁] := by
  have h0 : u.2.1.count true = 0 ∧ u.2.2.count true = 0 := by simp only [WrapUnit.nVars] at hn; omega
  simp [unitsForced, hf, h0.1, h0.2]

set_option maxHeartbeats 2000000 in
/-- **The rest of a detached tree matches the rest of its island core** on their island sites, when the tree and the
enlarged tree match as trees. -/
theorem matchAt_islandRest_of_tree (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    {one tm RL RR body : CExpr S} (pCv pC : ℕ × Bool) {U WL : List (Fin n)}
    (hCv : (portWordAt ws pCv).map X.letterOf = [aV]) (hC : (portWordAt ws pC).map X.letterOf = [a])
    (Eone : OExpr S [] [a]) (po : ℕ) (hoX : CExpr.expandVars X ws one = some (⟨[], [a], Eone⟩, [po]))
    (hoZ : ∀ (ρ : H) (t : Fin d), t ≠ c₁ → liftSum A dim σ P mat Pi readers Θ code hr ρ Eone [po] [t] = 0)
    (hoE : ∀ ρ : H, liftSum A dim σ P mat Pi readers Θ code hr ρ Eone [po] [c₁] =
      liftSum A dim σ P mat Pi readers Θ code hr ρ Eone [] [])
    (ERL : OExpr S ([aV] ++ (U ++ [a])) WL) (hRL : CExpr.expandVars X ws RL = some (⟨[aV] ++ (U ++ [a]), WL, ERL⟩, []))
    (ERR : OExpr S WL U) (pt : ℕ) (hRR : CExpr.expandVars X ws RR = some (⟨WL, U, ERR⟩, [pt]))
    (htZ : ∀ (ρ : H) (t : Fin d), t ≠ c₁ → liftSum A dim σ P mat Pi readers Θ code hr ρ ERR [pt] [t] = 0)
    (htE : ∀ ρ : H, liftSum A dim σ P mat Pi readers Θ code hr ρ ERR [pt] [c₁] =
      liftSum A dim σ P mat Pi readers Θ code hr ρ ERR [] [])
    (hJ : PlainAt dim σ P mat (Expr.comp ERL ERR))
    (hRv : ∀ o x, Expr.value dim mat (Expr.comp ERL ERR) o x = R U o x)
    (uo ut : WrapUnit S) (hfo : fc uo.1 = true) (hno : uo.nVars = 1) (hft : fc ut.1 = true) (hnt : ut.nVars = 1)
    (hWU : wrapUnits (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR)) =
      [uo] ++ (wrapUnits tm ++ [ut]))
    (lcu : ℕ) (pr pl : ℕ × Bool) (Ecu : OExpr S [aV, a] [aV, aV, a])
    (hcuX : CExpr.expandVars Xe ws' (.table lcu pr pl) = some (⟨[aV, a], [aV, aV, a], Ecu⟩, []))
    (u₀ : WordIdx dim [aV] → 𝕜)
    (hcu : ∀ m z, Expr.value dim mat Ecu m z =
      (if railLegV aV a m = (appendEquiv dim [aV] [a] z).1 ∧ railLegA aV a m = (appendEquiv dim [aV] [a] z).2
        then 1 else 0) * u₀ (railLegC aV a m))
    (hone : ∀ c, ∑ c', Expr.value dim mat cp c c' * u₀ c' = Expr.value dim mat Eone c ())
    (hT : TreeMatch A dim σ P mat Pi readers Θ code hr X Xe ws ws' fc c₁ aV a R cp tm body)
    (hTe : endsInTensor tm = true) (hRRe : endsInTensor RR = true)
    (hUFb : ∀ {v : List (Fin n)} (E' : OExpr S [aV, aV, a] v) (ps' : List ℕ),
      CExpr.expandVars Xe ws' body = some (⟨[aV, aV, a], v, E'⟩, ps') → ∀ (src : List (Option ℕ)) (y : List (Fin d)),
        src.length = ps'.length → (∀ s ∈ src, ∀ i ∈ s, i < y.length) →
        UnitForm A dim σ P mat Pi readers Θ code hr E' (keptPos src ps') (keptVals src y)) :
    MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws'
      (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR))
      (.comp (.table lcu pr pl) body)
      (islandSites fc c₁ (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR))
        (.comp (.table lcu pr pl) body)).1
      (islandSites fc c₁ (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR))
        (.comp (.table lcu pr pl) body)).2 := by
  intro u w E ps hE
  obtain ⟨u₀', v₀, w₀, e₁, e₂, p₁, p₂, he₁, he₂, hEq, rfl⟩ := expandVars_comp_inv hE
  cases hEq
  -- the rail
  obtain ⟨u₁, v₁, w₁, e₃, e₄, p₃, p₄, he₃, he₄, hEq₁, rfl⟩ := expandVars_comp_inv he₂
  rw [hRL] at he₃
  simp only [Option.some.injEq, Prod.mk.injEq] at he₃
  obtain ⟨hs, rfl⟩ := he₃
  cases hs
  rw [hRR] at he₄
  simp only [Option.some.injEq, Prod.mk.injEq] at he₄
  obtain ⟨hs, rfl⟩ := he₄
  cases hs
  cases hEq₁
  -- the tree between the colour wires
  obtain ⟨u₂, v₂, u₃, v₃, eV, er, pV, pr', hV, hr', hEq₂, rfl⟩ := expandVars_tensor_inv he₁
  obtain ⟨u₄, v₄, u₅, v₅, eot, eA, pot, pA, hot, hA', hEq₃, rfl⟩ := expandVars_tensor_inv hr'
  obtain ⟨u₆, v₆, w₆, eo, et, po', pt', heo, het, hEq₄, rfl⟩ := expandVars_comp_inv hot
  rw [hoX] at heo
  simp only [Option.some.injEq, Prod.mk.injEq] at heo
  obtain ⟨hs, rfl⟩ := heo
  cases hs
  rw [expandVars_identity_eq pCv hCv] at hV
  rw [expandVars_identity_eq pC hC] at hA'
  simp only [Option.some.injEq, Prod.mk.injEq] at hV hA'
  obtain ⟨hs, rfl⟩ := hV
  cases hs
  obtain ⟨hs, rfl⟩ := hA'
  cases hs
  obtain ⟨hu, Eb, pb, hb, hls, hlf, hbd, hrd, Hb⟩ := hT et pt' het
  cases hEq₄
  cases hEq₃
  have hv₄ : v₄ = U := by
    have h1 := congrArg (fun x : (Σ u v, OExpr S u v) => x.2.1) hEq₂
    simp only at h1
    exact (List.append_cancel_right (List.append_cancel_left h1)).symm
  subst hv₄
  cases hEq₂
  have hbE : CExpr.expandVars Xe ws' (.comp (.table lcu pr pl) body) =
      some (⟨[aV, a], v₄, Expr.comp Ecu Eb⟩, List.map (fun x => x + 1) [] ++ List.map (fun x => x + (1 + Expr.arity Ecu)) pb) :=
    expandVars_comp_eq hcuX hb
  refine ⟨Expr.comp Ecu Eb, _, hbE, ?_⟩
  -- the sites
  have hD : decoderUnits (CExpr.comp (.table lcu pr pl) body) = [] ++ (decoderUnits body ++ []) := by
    simp [decoderUnits]
  have hRo : (readoutUnits fc 0 [uo]).length = ([] : List (Fin S.coupons × ℕ)).length := by
    simp [readoutUnits, hfo]
  have hS : islandSites fc c₁ (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR))
      (.comp (.table lcu pr pl) body) =
      catSites ([], [some c₁]) (catSites (islandSites fc c₁ tm body) ([], [some c₁])) := by
    rw [islandSites_eq_U, hWU, hD, islandSitesU_append _ _ _ _ _ _ hRo, islandSitesU_append _ _ _ _ _ _ hrd]
    simp [islandSitesU, unitsForced_forced_single fc c₁ uo hfo hno, unitsForced_forced_single fc c₁ ut hft hnt]
    rfl
  rw [hS]
  generalize islandSites fc c₁ tm body = sT at hls hlf hbd Hb
  obtain ⟨sb, fb⟩ := sT
  simp only at hls hlf hbd Hb
  have bt := (CExpr.expandVars_spec X ws tm het).2
  have bb := (CExpr.expandVars_spec Xe ws' body hb).2
  simp only at bt bb
  have bo : ∀ p ∈ ([po] : List ℕ), p < Expr.arity Eone := by
    have := (CExpr.expandVars_spec X ws one hoX).2; simpa using this
  have bR : ∀ p ∈ ([pt] : List ℕ), p < Expr.arity ERR := by
    have := (CExpr.expandVars_spec X ws RR hRR).2; simpa using this
  rw [show catSites (([] : List (Option ℕ)), [some c₁]) (catSites (sb, fb) ([], [some c₁])) =
      (shiftSrc 1 sb, [some c₁] ++ (fb ++ [some c₁])) from by simp [catSites, shiftSrc]]
  refine ⟨by simp [shiftSrc, hls], by simp [hlf] <;> omega, ?_, ?_⟩
  · intro s hs i hi
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
    have := hbd s₀ hs₀ i₀ hi₀
    simp; omega
  intro y hy
  rcases y with _ | ⟨t₁, y₁⟩
  · simp at hy
  rcases List.eq_nil_or_concat y₁ with rfl | ⟨ytm, t₂, rfl⟩
  · simp at hy
  rw [List.concat_eq_append] at hy ⊢
  have hyt : ytm.length = pt'.length := by simp at hy; omega
  have hok : ForcedOK ([some c₁] ++ (fb ++ [some c₁])) (t₁ :: (ytm ++ [t₂])) ↔
      t₁ = c₁ ∧ ForcedOK fb ytm ∧ t₂ = c₁ := by
    rw [show t₁ :: (ytm ++ [t₂]) = [t₁] ++ (ytm ++ [t₂]) from rfl, forcedOK_append_iff rfl,
      forcedOK_append_iff (by omega), forcedOK_single_iff, forcedOK_single_iff]
  have bCT : ∀ p ∈ compM [po] pt' Eone, p < Expr.arity (Expr.comp Eone et) := by
    intro p hp
    simp only [compM, List.map_cons, List.map_nil, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    have := arity_pos_gen Eone
    simp only [Expr.arity]
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · have := bo po (by simp); omega
    · have := bt q hq; omega
  have bT2 : ∀ p ∈ compM (compM [po] pt' Eone) [] (Expr.comp Eone et),
      p < Expr.arity (Expr.tensor (Expr.comp Eone et) (Expr.id (S := S) [a])) := by
    intro p hp
    simp only [compM, List.map_nil, List.append_nil, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have := bCT q (by simpa [compM] using hq)
    simp only [Expr.arity] at this ⊢
    omega
  have bW1 : ∀ p ∈ compM [] (compM (compM [po] pt' Eone) [] (Expr.comp Eone et)) (Expr.id (S := S) [aV]),
      p < Expr.arity (Expr.tensor (Expr.id (S := S) [aV]) (Expr.tensor (Expr.comp Eone et) (Expr.id (S := S) [a]))) := by
    intro p hp
    simp only [compM, List.map_nil, List.nil_append, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have := bT2 q (by simpa [compM] using hq)
    simp only [Expr.arity] at this ⊢
    omega
  constructor
  · intro hno
    rw [hok] at hno
    by_cases h₁ : t₁ = c₁
    · by_cases h₂ : t₂ = c₁
      · have hfb : ¬ ForcedOK fb ytm := fun hf => hno ⟨h₁, hf, h₂⟩
        have hUF := unitForm_of_endsInTensor A dim σ P mat Pi readers Θ code hr X ws complete tm hTe et pt' het ytm hyt
        have zt : LiftZero A dim σ P mat Pi readers Θ code hr et pt' ytm := fun ρ => by
          rw [← hUF ρ, liftU_eq_zero_of_halfU ((Hb ytm hyt).1 hfb ρ)]
          ext p q; simp [leftExtend]
        have z2 := LiftZero.comp_right (yf := [t₁]) complete Eone bo rfl zt
        have z3 := LiftZero.tensor_left (yg := []) complete (Expr.id (S := S) [a]) [] bCT (by simp [compM, hyt]) z2
        have z4 := LiftZero.tensor_right (pf := []) (yf := []) complete (Expr.id (S := S) [aV]) (by simp) rfl z3
        have z5 := LiftZero.comp_left complete (Expr.comp ERL ERR) (List.map (fun x => x + 1) [] ++
          List.map (fun x => x + (1 + Expr.arity ERL)) [pt]) [t₂] bW1 (by simp [compM, hyt]) z4
        simpa [compM] using z5
      · have z1 : LiftZero A dim σ P mat Pi readers Θ code hr ERR [pt] [t₂] := fun ρ => htZ ρ t₂ h₂
        have z2 := LiftZero.comp_right (pf := []) (yf := []) complete ERL (by simp) rfl z1
        have z3 := LiftZero.comp_right (yf := t₁ :: ytm) complete
          (Expr.tensor (Expr.id (S := S) [aV]) (Expr.tensor (Expr.comp Eone et) (Expr.id (S := S) [a]))) bW1
          (by simp [compM, hyt]) z2
        simpa [compM] using z3
    · have z1 : LiftZero A dim σ P mat Pi readers Θ code hr Eone [po] [t₁] := fun ρ => hoZ ρ t₁ h₁
      have z2 := LiftZero.comp_left complete et pt' ytm bo rfl z1
      have z3 := LiftZero.tensor_left (yg := []) complete (Expr.id (S := S) [a]) [] bCT (by simp [compM, hyt]) z2
      have z4 := LiftZero.tensor_right (pf := []) (yf := []) complete (Expr.id (S := S) [aV]) (by simp) rfl z3
      have z5 := LiftZero.comp_left complete (Expr.comp ERL ERR) (List.map (fun x => x + 1) [] ++
        List.map (fun x => x + (1 + Expr.arity ERL)) [pt]) [t₂] bW1 (by simp [compM, hyt]) z4
      simpa [compM] using z5
  · intro hyes
    obtain ⟨ht₁, hfb, ht₂⟩ := hok.mp hyes
    subst t₁ t₂
    have hbs : ∀ s ∈ sb, ∀ i ∈ s, i < ytm.length := fun s hs i hi => hyt ▸ hbd s hs i hi
    have hkv : keptVals (shiftSrc 1 sb) (c₁ :: (ytm ++ [c₁])) = keptVals sb ytm := by
      show keptVals (shiftSrc [c₁].length sb) ([c₁] ++ (ytm ++ [c₁])) = _
      rw [keptVals_append_right]
      exact keptVals_append_left hbs
    have hkp : keptPos (shiftSrc 1 sb)
        (List.map (fun x => x + 1) [] ++ List.map (fun x => x + (1 + Expr.arity Ecu)) pb) =
        nilCompMarks (keptPos sb pb) Ecu := by
      show keptPos (shiftSrc 1 sb) _ = _
      simp only [List.map_nil, List.nil_append, nilCompMarks]
      rw [keptPos_shift, keptPos_map]
    rw [hkv, hkp]
    have hUFp := unitForm_of_endsInTensor A dim σ P mat Pi readers Θ code hr X ws complete
      (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR))
      (by simp [endsInTensor, hRRe]) _ _ hE (c₁ :: (ytm ++ [c₁])) hy
    have hUFq : UnitForm A dim σ P mat Pi readers Θ code hr (Expr.comp Ecu Eb) (nilCompMarks (keptPos sb pb) Ecu)
        (keptVals sb ytm) := by
      have := unitForm_comp (A := A) (σ := σ) (P := P) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr) complete Ecu Eb
        (pf := []) (yf := []) (by simp) rfl (hUFb Eb pb hb sb ytm hls hbs)
      simpa [nilCompMarks] using this
    refine liftEq_of_uEq hUFp hUFq (uEq_of_halfU fun ρ => ?_)
    have hle := LiftEq.comp (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr)
      complete (f := Expr.tensor (Expr.id [aV]) (Expr.tensor (Expr.comp Eone et) (Expr.id [a])))
      (f' := Expr.tensor (Expr.id [aV]) (Expr.tensor (Expr.comp Eone et) (Expr.id [a])))
      (g := Expr.comp ERL ERR) (g' := Expr.comp ERL ERR)
      (pf := compM [] (compM (compM [po] pt' Eone) [] (Expr.comp Eone et)) (Expr.id [aV]))
      (pf' := compM [] (compM (compM [] pt' Eone) [] (Expr.comp Eone et)) (Expr.id [aV]))
      (yf := [] ++ (([c₁] ++ ytm) ++ [])) (yf' := [] ++ (([] ++ ytm) ++ [])) bW1
      (by
        intro p hp
        simp only [compM, List.map_nil, List.nil_append, List.append_nil, List.mem_map] at hp
        obtain ⟨q, ⟨r, ⟨s₀, hs₀, rfl⟩, rfl⟩, rfl⟩ := hp
        have := bt s₀ hs₀
        simp only [Expr.arity]; omega)
      (by simp [compM, hyt]) (by simp [compM, hyt])
      (LiftEq.tensor (pf := []) (pf' := []) (yf := []) (yf' := []) complete (by simp) (by simp) rfl rfl
        (LiftEq.refl _ _ _)
        (LiftEq.tensor complete bCT
          (by
            intro p hp
            simp only [compM, List.map_nil, List.nil_append, List.mem_map] at hp
            obtain ⟨q, hq, rfl⟩ := hp
            have := bt q hq
            simp only [Expr.arity]; omega)
          (by simp [compM, hyt]) (by simp [compM, hyt])
          (LiftEq.comp (pf' := []) (yf' := []) complete bo (by simp) rfl rfl hoE (LiftEq.refl _ _ _))
          (LiftEq.refl _ _ _)))
      (LiftEq.comp (pf := []) (pf' := []) (pg := [pt]) (pg' := []) (yf := []) (yf' := []) (yg := [c₁]) (yg' := [])
        complete (by simp) (by simp) rfl rfl (LiftEq.refl _ _ _) htE)
    have hroot := halfU_root_rail (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ) (code := code)
      (hr := hr) complete readers_complete aV a et bt hyt Eb Ecu Eone cp hJ (R v₄) hRv u₀ hcu hone
      ((Hb ytm hyt).2 hfb) ρ
    have e1 : halfU A dim σ P mat Pi readers Θ code hr ρ
        (Expr.comp (Expr.tensor (Expr.id [aV]) (Expr.tensor (Expr.comp Eone et) (Expr.id [a]))) (Expr.comp ERL ERR))
        (List.map (fun x => x + 1) (compM [] (compM (compM [po] pt' Eone) [] (Expr.comp Eone et)) (Expr.id (S := S) [aV])) ++
          List.map (fun x => x + (1 + Expr.arity
            (Expr.tensor (Expr.id (S := S) [aV]) (Expr.tensor (Expr.comp Eone et) (Expr.id (S := S) [a])))))
            (List.map (fun x => x + 1) [] ++ List.map (fun x => x + (1 + Expr.arity ERL)) [pt]))
        ([] ++ (([c₁] ++ ytm) ++ []) ++ ([] ++ [c₁])) =
      halfU A dim σ P mat Pi readers Θ code hr ρ
        (Expr.comp (Expr.tensor (Expr.id [aV]) (Expr.tensor (Expr.comp Eone et) (Expr.id [a]))) (Expr.comp ERL ERR))
        (List.map (fun x => x + 1) (compM [] (compM (compM [] pt' Eone) [] (Expr.comp Eone et)) (Expr.id (S := S) [aV])) ++
          List.map (fun x => x + (1 + Expr.arity
            (Expr.tensor (Expr.id (S := S) [aV]) (Expr.tensor (Expr.comp Eone et) (Expr.id (S := S) [a])))))
            (List.map (fun x => x + 1) [] ++ List.map (fun x => x + (1 + Expr.arity ERL)) []))
        ([] ++ (([] ++ ytm) ++ []) ++ ([] ++ [])) := by
      simp only [halfU, liftU]
      rw [hle ρ]
    simp only [List.nil_append, List.append_nil, List.singleton_append, List.cons_append, compM] at e1
    refine e1.trans (Eq.trans ?_ hroot.symm)
    simp only [compM, whiskerMarks, nilCompMarks, List.map_nil, List.nil_append, List.append_nil]
    rfl

end SymPlGH.Paper.Section14Record
