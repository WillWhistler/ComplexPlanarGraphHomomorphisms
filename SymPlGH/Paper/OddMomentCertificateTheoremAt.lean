module

public import SymPlGH.Paper.OddMomentCertificateTheorem
public import SymPlGH.Paper.OddMomentCertificateSettingAt
public import SymPlGH.Paper.PowRowsAt.Frt

/-!
# Theorem 43.4 at the period of the fixed choice with unit diagonal

The statements of `SymPlGH.Paper.OddMomentCertificateTheorem` at a period `ℓ` of a choice with unit
diagonal (even, `ℓ ≥ 2`, passing the test of a period), in particular at the least period of the choice
`(H, θ)` with scalar `1` and unit diagonal fixed in Section 43.1 (`cert_43_4_scalar_ofL`): the synchronised
power, its given tensors, the gadgets and the head–tail test are taken at `ℓ`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentCertificate

open SymPlGH.Decision.Compile.Bal.OrdPal.PowPal
open SymPlGH.Decision.Compile.Bal.OrdPal (nCls hN momN clsN posRep D_ne clsOf repF entry_val c0N gval_repBy)
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.Decision.RealTest
open SymPlGH.Decision.Diagram SymPlGH.Decision.Compile SymPlGH.Decision.Replica
open PlanarHom SymPlGH
open scoped BigOperators

/-- **Theorem 43.4, from the isometry of the encodings and Lemma 43.2 for the maps of (M3).** -/
theorem cert_43_4_ofL {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (L : List ℝ)
    (hb : SymPlGH.Decision.Branch.branchOf c = .ordinaryOdd) (hd : Denotes c (.ordinary P))
    (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L)
    (ℓ : ℕ) (hℓ1 : 1 < ℓ) (hℓ2 : ℓ % 2 = 0) (hℓB : SymPlGH.Decision.Compile.Bal.OrdPal.periodB c ℓ = true)
    [NeZero (nCls c)]
    (Z : Cert (Fintype.card (colL c ℓ)) (givFM (readG (psiTL c ℓ (envOf L)) (givTL c ℓ (envOf L)))))
    (hZ : Z.Sentence (nCls c) (ℓ))
    (hiso : ∀ n, ((Z.K.enc (Z.XT n)).map fun e => fmul (Z.xc ^ n) (Z.K.ssz e.1) (Z.xc ^ n)
      (fadj (Z.K.ssz e.1) (Z.xc ^ n) e.2) e.2).sum = fid (Z.xc ^ n))
    (hctx : ∀ {n m : ℕ} {f : FM}, GenE Z n m f →
      Z.K.InCtx (Z.K.enc (Z.XT n)) (Z.K.enc (Z.XT m)) (Z.xc ^ n) (Z.xc ^ m) f) :
    (EdgeProblem.ordinary P).FRT ∧
    ∃ π : Fin q → Fin (nCls c), (∀ x, (π x : ℕ) = clsN c x) ∧
      ∀ (k : ℕ) (t : Matrix (Fin q) (Fin q) P.field.K),
        t ∈ SymPlGH.FiniteType.ordinaryExactTables (Matrix.of P.interaction.table) (k * ℓ) →
        ∃ (f : Fin q × Fin q → SymPlGH.Decision.Arithmetic.cycField (ℓ)) (c' : ℂ), c' ≠ 0 ∧
          (∃ (x₀ : Fin q) (n : ℕ), c' = P.field.complexEmbedding (P.interaction.table x₀ x₀) ^ n) ∧
          (∀ x y, P.field.complexEmbedding (t x y) = c' * (f (x, y) : ℂ)) ∧
          ∃ G ∈ Z.V, ∀ w : Fin (SymPlGH.Decision.Arithmetic.mixedPrefix (ℓ) + 1) → Fin q × Fin q,
            G (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).1
                (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).2 =
              SymPlGH.Decision.Replica.mixedReplica (ℓ) (SymPlGH.Decision.Arithmetic.mixedExp (ℓ)) f w := by
  obtain ⟨hψ, hT, hwalk⟩ := setting_walkL P c L hb hd hS hD ℓ hℓ1 hℓ2 hℓB
  have hmemV : ∀ u, TSweep (givTL c ℓ (envOf L)) [.A, .A] u → flat 2 0 (fun z _ => u z) ∈ Z.V :=
    fun u hu => tsweep_mem_V _ hψ _ Z hZ.1 hiso hctx hu
  have Lf := Classical.choice hS
  obtain ⟨-, hr, hc, L', hL', he'⟩ := id hd
  change c.rows = q at hr
  change c.cols = q at hc
  have he : ∀ x y : Fin q, NumC.Good (envOf L') (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L') (c.entry x y) :=
    fun x y => he' x y
  have hq : 0 < q := by
    obtain ⟨x, -⟩ := SymPlGH.Decision.Branch.exists_row Lf.toPeriodicLift ⟨0, Lf.order_pos⟩
    exact lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hag : ∀ x z : Fin q, NumC.Good (envOf L) (c.entry x z) ∧ NumC.Good (envOf L') (c.entry x z) ∧
      NumC.val (envOf L) (c.entry x z) = NumC.val (envOf L') (c.entry x z) ∧
      NumC.val (envOf L) (c.entry x z) ≠ 0 := by
    intro x z
    have h1 := hD.2 x z
    have h2 := he x z
    refine ⟨h1.1, h2.1, h1.2.symm.trans h2.2, ?_⟩
    rw [← h1.2]
    exact D_ne Lf.toPeriodicLift x z
  -- the conjugate of the drawn table lies in `V`
  have hdrawn : ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E) (h : ℕ),
      Nonempty (OrderedBoundaryDrawing G) → (∀ i, G.degree (.inl i) = h) → h % ℓ = 0 →
      (fun i j => star (drawnTabL c ℓ (envOf L') G i j)) ∈ Z.V := by
    intro V E _ _ G h hG hdeg hh
    obtain ⟨u, κ, hu, hdu⟩ := hwalk V E G h hG hdeg hh
    rw [← drawnTabL_agree hr hag (hr ▸ hq) G, hdu, flat_star]
    have : (fun i j => star ((κ • fun i j => star (flat 2 0 (fun z _ => u z) i j)) i j)) =
        star κ • flat (C := colL c ℓ) 2 0 (fun z _ => u z) := by
      funext i j; simp
    rw [this]
    exact Submodule.smul_mem _ _ (hmemV u hu)
  refine ⟨?_, ?_⟩
  · refine ordOdd_frt_of_drawnL P hS Lf hL' hr hc he ℓ hℓ1 hℓ2 hℓB {v | ∃ w ∈ Z.V, v = fun i j => star (w i j)}
      (fun v hv p hp => ?_) (fun V E _ _ G hG hdeg => ?_)
    · obtain ⟨w, hw, rfl⟩ := hv
      simp only
      rw [hZ.2 w hw p hp]
    · have hm := hdrawn V E G _ hG hdeg (half_sheetPeriod_modL P hS hℓ2)
      refine Submodule.subset_span ⟨_, hm, ?_⟩
      funext i j; simp [drawnTabL]
  · have hl : 0 < ℓ := by omega
    have hl1 : 1 < ℓ := hℓ1
    have hcop : ∀ i, (SymPlGH.Decision.Arithmetic.mixedExp (ℓ) i).Coprime (ℓ) :=
      SymPlGH.Decision.Arithmetic.mixedExp_coprime hl1
    have hcl : Lf.colClass = Lf.rowClass := Lf.class_eq.symm
    have hph : Lf.colPhase = Lf.rowPhase := Lf.phase_eq.symm
    refine ⟨clsOf Lf.toPeriodicLift hr hc hL' he, fun _ => rfl, fun k t ht => ?_⟩
    have hh : k * ℓ % ℓ = 0 := Nat.mul_mod_left _ _
    obtain ⟨V, E, hV, hE, G, hDr, hdeg, htab⟩ := exact_table_classesL Lf.toPeriodicLift hL' hr hc he hcl hph ℓ hℓ1 hℓ2 hℓB
      P.field.complexEmbedding (Matrix.of P.interaction.table) (fun _ _ => rfl) hh ht
    obtain ⟨g, hg1, hgt⟩ := classTable_fieldL Lf.toPeriodicLift hL' hr hc he hcl hph ℓ hℓ1 hℓ2 hℓB G
    refine ⟨fun p => g ![clsOf Lf.toPeriodicLift hr hc hL' he p.1, clsOf Lf.toPeriodicLift hr hc hL' he p.2],
      NumC.val (envOf L') (c0N c) ^ Fintype.card E, ?_, ?_, fun x y => ?_,
      fun i j => star (drawnTabL c ℓ (envOf L') G i j), hdrawn V E G (k * ℓ) hDr hdeg hh, fun w => ?_⟩
    · have h0 : 0 < nCls c := Nat.pos_of_ne_zero (NeZero.ne _)
      refine pow_ne_zero _ ?_
      rw [show c0N c = c.entry (repF hr h0) (repF hr h0) from rfl, entry_val he]
      exact D_ne Lf.toPeriodicLift _ _
    · have h0 : 0 < nCls c := Nat.pos_of_ne_zero (NeZero.ne _)
      refine ⟨repF hr h0, Fintype.card E, ?_⟩
      rw [show c0N c = c.entry (repF hr h0) (repF hr h0) from rfl, entry_val he]
    · rw [htab x y, hg1]
    · have key : drawnTabL c ℓ (envOf L') G
          (posRep _ (nCls c) fun i => (clsOf Lf.toPeriodicLift hr hc hL' he (w i).1,
            clsOf Lf.toPeriodicLift hr hc hL' he (w i).2)).1
          (posRep _ (nCls c) fun i => (clsOf Lf.toPeriodicLift hr hc hL' he (w i).1,
            clsOf Lf.toPeriodicLift hr hc hL' he (w i).2)).2 =
          star (SymPlGH.Decision.Replica.mixedReplica (ℓ) (SymPlGH.Decision.Arithmetic.mixedExp (ℓ))
            (fun p => g ![clsOf Lf.toPeriodicLift hr hc hL' he p.1, clsOf Lf.toPeriodicLift hr hc hL' he p.2]) w) := by
        refine (flat_apply_idx (C := Fin (degL ℓ) → Fin (nCls c)) (m := 2) (n := 0) _
          [fun i => (clsOf Lf.toPeriodicLift hr hc hL' he (w i).1), fun i => (clsOf Lf.toPeriodicLift hr hc hL' he (w i).2)]
          [] rfl rfl).trans ?_
        simp only [twoMarkTab]
        rw [gval_repBy G (fun t C C' => NumC.val (envOf L') (NumC.npow (hN c C C') (expL ℓ t)))
          (fun t v C => NumC.val (envOf L') (momN c (expL ℓ t) (G.degree (.inr v)) C)),
          SymPlGH.Decision.Replica.mixedReplica_apply, star_prod, star_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hgt _ (hcop i)]
        rfl
      simp only
      rw [key, star_star]

/-- **Theorem 43.4 at scalar 1, from the isometry of the encodings and Lemma 43.2 for the maps of
(M3).** Under the assumption of Section 43.1, a choice with scalar `1` and unit diagonal whose period is
`ℓ`, the values of the gadgets lie in `ℚ(ζ_ℓ)` and the certified space contains `pw(f)` for the value
`f` itself. -/
theorem cert_43_4_scalar_ofL {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (L : List ℝ)
    (hb : SymPlGH.Decision.Branch.branchOf c = .ordinaryOdd) (hd : Denotes c (.ordinary P))
    (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L) (ℓ : ℕ) [NeZero (nCls c)]
    (hsc : ∃ Lf : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y),
      Lf.scale = 1 ∧ SymPlGH.Paper.OddMomentSharp.IsUnitPeriod Lf ℓ ∧
        ∀ l, SymPlGH.Paper.OddMomentSharp.IsUnitPeriod Lf l → ℓ ≤ l)
    (Z : Cert (Fintype.card (colL c ℓ)) (givFM (readG (psiTL c ℓ (envOf L)) (givTL c ℓ (envOf L)))))
    (hZ : Z.Sentence (nCls c) (ℓ))
    (hiso : ∀ n, ((Z.K.enc (Z.XT n)).map fun e => fmul (Z.xc ^ n) (Z.K.ssz e.1) (Z.xc ^ n)
      (fadj (Z.K.ssz e.1) (Z.xc ^ n) e.2) e.2).sum = fid (Z.xc ^ n))
    (hctx : ∀ {n m : ℕ} {f : FM}, GenE Z n m f →
      Z.K.InCtx (Z.K.enc (Z.XT n)) (Z.K.enc (Z.XT m)) (Z.xc ^ n) (Z.xc ^ m) f) :
    (EdgeProblem.ordinary P).FRT ∧
    ∃ π : Fin q → Fin (nCls c), (∀ x, (π x : ℕ) = clsN c x) ∧
      ∀ (k : ℕ) (t : Matrix (Fin q) (Fin q) P.field.K),
        t ∈ SymPlGH.FiniteType.ordinaryExactTables (Matrix.of P.interaction.table) (k * ℓ) →
        ∃ f : Fin q × Fin q → SymPlGH.Decision.Arithmetic.cycField (ℓ),
          (∀ x y, P.field.complexEmbedding (t x y) = (f (x, y) : ℂ)) ∧
          ∃ G ∈ Z.V, ∀ w : Fin (SymPlGH.Decision.Arithmetic.mixedPrefix (ℓ) + 1) → Fin q × Fin q,
            G (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).1
                (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).2 =
              SymPlGH.Decision.Replica.mixedReplica (ℓ) (SymPlGH.Decision.Arithmetic.mixedExp (ℓ)) f w := by
  obtain ⟨Lf, hs1, hU, -⟩ := hsc
  have hℓ1 : 1 < ℓ := hU.1
  have hℓ2 : ℓ % 2 = 0 := hU.2.1
  have hℓB : SymPlGH.Decision.Compile.Bal.OrdPal.periodB c ℓ = true :=
    (SymPlGH.Paper.OddMomentSharp.periodB_iff_exists_lift hd hS hℓ1 hℓ2).2 ⟨Lf, hU⟩
  obtain ⟨hfrt, π, hπ, hall⟩ := cert_43_4_ofL P c L hb hd hS hD ℓ hℓ1 hℓ2 hℓB Z hZ hiso hctx
  have hl : 0 < ℓ := by omega
  refine ⟨hfrt, π, hπ, fun k t ht => ?_⟩
  obtain ⟨f, c', -, ⟨x₀, n, rfl⟩, htf, G, hG, hread⟩ := hall k t ht
  have hD0 : P.field.complexEmbedding (P.interaction.table x₀ x₀) ^ ℓ = 1 := by
    rw [SymPlGH.Paper.OddMomentSharp.entry_rows Lf x₀ x₀, hs1, hU.2.2.1, one_mul, mul_one, ← sq, ← pow_mul,
      mul_comm, pow_mul, hU.2.2.2.1, one_pow]
  have hc : (P.field.complexEmbedding (P.interaction.table x₀ x₀) ^ n) ^ ℓ = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hD0, one_pow]
  set u : SymPlGH.Decision.Arithmetic.cycField (ℓ) :=
    ⟨_, SymPlGH.Decision.Arithmetic.mem_cycField hl hc⟩
  refine ⟨fun p => u * f p, fun x y => by rw [htf]; rfl, ?_⟩
  set κ : ℂ := ∏ i, ((SymPlGH.Decision.Arithmetic.cycTwist (ℓ)
    (SymPlGH.Decision.Arithmetic.mixedExp (ℓ) i) u : _) : ℂ)
  refine ⟨κ • G, Submodule.smul_mem _ _ hG, fun w => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hread, SymPlGH.Decision.Replica.mixedReplica_apply, SymPlGH.Decision.Replica.mixedReplica_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, IntermediateField.coe_mul]

end SymPlGH.Paper.OddMomentCertificate
