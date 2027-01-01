module

public import SymPlGH.Paper.OddMomentCertificateV
public import SymPlGH.Paper.OddMomentSharp.A.PowOrder
public import SymPlGH.Paper.OddMomentCertificateSetting

/-!
# Theorem 43.4 for the certificate of Section 43

A certificate of the case (Section 43.3, with no numbering, `𝒩 = ℂ`) at the colour wire `C = ℂ^{qR c}`
of the synchronised power, whose given tensors are those of Section 43.1 computed from the code
(`givT`, read on colour wires through `emb`, `psiT`), and whose sentence is true (`Cert.Sentence`: its
identities and the head–tail test on its certified space `Cert.V`). Then the matrix has finite type,
and the certified space `V`, read at the colours, contains the power `pw(f)` of the value `f` of every
connected gadget with two terminals whose degrees are positive multiples of the period `ℓ` of the
choice with unit diagonal.

`tsweep_mem_V`: the reading of every typed plane diagram of the given tensors with two even legs lies
in `V` (through `tsweep_read`, the step "Representatives reach every diagram", Lemma 43.3 and
Lemma 43.2).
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

section Generic

variable {C : Type} [Fintype C] [ColNum C] [DecidableEq C] [Nonempty C]

/-- **Typed plane diagrams with two even legs lie in the certified space.** -/
theorem tsweep_mem_V (ψ : C → C → ℂ) (hψ : ∀ c, ∑ x, ψ c x * star (ψ c x) = 1) (TG : TGiv C)
    (Z : Cert (Fintype.card C) (givFM (readG ψ TG))) (hZ : Z.Holds)
    (hiso : ∀ n, ((Z.K.enc (Z.XT n)).map fun e => fmul (Z.xc ^ n) (Z.K.ssz e.1) (Z.xc ^ n)
      (fadj (Z.K.ssz e.1) (Z.xc ^ n) e.2) e.2).sum = fid (Z.xc ^ n))
    (hctx : ∀ {n m : ℕ} {f : FM}, GenE Z n m f →
      Z.K.InCtx (Z.K.enc (Z.XT n)) (Z.K.enc (Z.XT m)) (Z.xc ^ n) (Z.xc ^ m) f)
    {u : List C → ℂ} (hu : TSweep TG [.A, .A] u) : flat 2 0 (fun z _ => u z) ∈ Z.V := by
  have hp := tsweep_read ψ hψ hu
  have hp' : Plane (readG ψ TG) 2 u := hp.ext fun z hz => by
    match z, hz with
    | [x, y], _ => simp [read, rd]
  exact plane_mem_V Z hZ (readG ψ TG) rfl hiso hctx hp'

end Generic

theorem flat_star {C : Type} [Fintype C] [ColNum C] [Nonempty C] (u : List C → ℂ) :
    flat 2 0 (fun z _ => star (u z)) = fun i j => star (flat 2 0 (fun z _ => u z) i j) := by
  funext i j
  simp only [flat]
  split_ifs <;> simp

/-- **Theorem 43.4, from the isometry of the encodings and Lemma 43.2 for the maps of (M3).** -/
theorem cert_43_4_of {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (L : List ℝ)
    (hb : SymPlGH.Decision.Branch.branchOf c = .ordinaryOdd) (hd : Denotes c (.ordinary P))
    (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L) [NeZero (nCls c)]
    (Z : Cert (OrdPal.qRAt OrdPal.PeriodFn.least c) (givFM (readG (psiT c (envOf L)) (givT c (envOf L)))))
    (hZ : Z.Sentence (nCls c) (OrdPal.ordLAt OrdPal.PeriodFn.least c))
    (hiso : ∀ n, ((Z.K.enc (Z.XT n)).map fun e => fmul (Z.xc ^ n) (Z.K.ssz e.1) (Z.xc ^ n)
      (fadj (Z.K.ssz e.1) (Z.xc ^ n) e.2) e.2).sum = fid (Z.xc ^ n))
    (hctx : ∀ {n m : ℕ} {f : FM}, GenE Z n m f →
      Z.K.InCtx (Z.K.enc (Z.XT n)) (Z.K.enc (Z.XT m)) (Z.xc ^ n) (Z.xc ^ m) f) :
    (EdgeProblem.ordinary P).FRT ∧
    ∃ π : Fin q → Fin (nCls c), (∀ x, (π x : ℕ) = clsN c x) ∧
      ∀ (k : ℕ) (t : Matrix (Fin q) (Fin q) P.field.K),
        t ∈ SymPlGH.FiniteType.ordinaryExactTables (Matrix.of P.interaction.table) (k * OrdPal.ordLAt OrdPal.PeriodFn.least c) →
        ∃ (f : Fin q × Fin q → SymPlGH.Decision.Arithmetic.cycField (OrdPal.ordLAt OrdPal.PeriodFn.least c)) (c' : ℂ), c' ≠ 0 ∧
          (∃ (x₀ : Fin q) (n : ℕ), c' = P.field.complexEmbedding (P.interaction.table x₀ x₀) ^ n) ∧
          (∀ x y, P.field.complexEmbedding (t x y) = c' * (f (x, y) : ℂ)) ∧
          ∃ G ∈ Z.V, ∀ w : Fin (SymPlGH.Decision.Arithmetic.mixedPrefix (OrdPal.ordLAt OrdPal.PeriodFn.least c) + 1) → Fin q × Fin q,
            G (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).1
                (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).2 =
              SymPlGH.Decision.Replica.mixedReplica (OrdPal.ordLAt OrdPal.PeriodFn.least c) (SymPlGH.Decision.Arithmetic.mixedExp (OrdPal.ordLAt OrdPal.PeriodFn.least c)) f w := by
  obtain ⟨hψ, hT, hwalk⟩ := setting_walk P c L hb hd hS hD
  have hmemV : ∀ u, TSweep (givT c (envOf L)) [.A, .A] u → flat 2 0 (fun z _ => u z) ∈ Z.V :=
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
      Nonempty (OrderedBoundaryDrawing G) → (∀ i, G.degree (.inl i) = h) → h % OrdPal.ordLAt OrdPal.PeriodFn.least c = 0 →
      (fun i j => star (OrdPal.drawnTabAt OrdPal.PeriodFn.least c (envOf L') G i j)) ∈ Z.V := by
    intro V E _ _ G h hG hdeg hh
    obtain ⟨u, κ, hu, hdu⟩ := hwalk V E G h hG hdeg hh
    rw [← OrdPal.drawnTab_agreeAt OrdPal.PeriodFn.least hr hag (hr ▸ hq) G, hdu, flat_star]
    have : (fun i j => star ((κ • fun i j => star (flat 2 0 (fun z _ => u z) i j)) i j)) =
        star κ • flat (C := OrdPal.ordColAt OrdPal.PeriodFn.least c) 2 0 (fun z _ => u z) := by
      funext i j; simp
    rw [this]
    exact Submodule.smul_mem _ _ (hmemV u hu)
  refine ⟨?_, ?_⟩
  · refine OrdPal.ordOdd_frt_of_drawnAt OrdPal.PeriodFn.least P hS Lf hL' hr hc he {v | ∃ w ∈ Z.V, v = fun i j => star (w i j)}
      (fun v hv p hp => ?_) (fun V E _ _ G hG hdeg => ?_)
    · obtain ⟨w, hw, rfl⟩ := hv
      simp only
      rw [hZ.2 w hw p hp]
    · have hm := hdrawn V E G _ hG hdeg (OrdPal.half_sheetPeriod_modAt OrdPal.PeriodFn.least P hS c)
      refine Submodule.subset_span ⟨_, hm, ?_⟩
      funext i j; simp [OrdPal.drawnTabAt]
  · have hl : 0 < OrdPal.ordLAt OrdPal.PeriodFn.least c := by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega
    have hl1 : 1 < OrdPal.ordLAt OrdPal.PeriodFn.least c := by have := OrdPal.ordL_half_posAt OrdPal.PeriodFn.least c; have := OrdPal.ordL_eqAt OrdPal.PeriodFn.least c; omega
    have hcop : ∀ i, (SymPlGH.Decision.Arithmetic.mixedExp (OrdPal.ordLAt OrdPal.PeriodFn.least c) i).Coprime (OrdPal.ordLAt OrdPal.PeriodFn.least c) :=
      SymPlGH.Decision.Arithmetic.mixedExp_coprime hl1
    have hcl : Lf.colClass = Lf.rowClass := Lf.class_eq.symm
    have hph : Lf.colPhase = Lf.rowPhase := Lf.phase_eq.symm
    refine ⟨clsOf Lf.toPeriodicLift hr hc hL' he, fun _ => rfl, fun k t ht => ?_⟩
    have hh : k * OrdPal.ordLAt OrdPal.PeriodFn.least c % OrdPal.ordLAt OrdPal.PeriodFn.least c = 0 := Nat.mul_mod_left _ _
    obtain ⟨V, E, hV, hE, G, hDr, hdeg, htab⟩ := OrdPal.exact_table_classesAt OrdPal.PeriodFn.least Lf.toPeriodicLift hL' hr hc he hcl hph
      P.field.complexEmbedding (Matrix.of P.interaction.table) (fun _ _ => rfl) hh ht
    obtain ⟨g, hg1, hgt⟩ := OrdPal.classTable_fieldAt OrdPal.PeriodFn.least Lf.toPeriodicLift hL' hr hc he hcl hph G
    refine ⟨fun p => g ![clsOf Lf.toPeriodicLift hr hc hL' he p.1, clsOf Lf.toPeriodicLift hr hc hL' he p.2],
      NumC.val (envOf L') (c0N c) ^ Fintype.card E, ?_, ?_, fun x y => ?_,
      fun i j => star (OrdPal.drawnTabAt OrdPal.PeriodFn.least c (envOf L') G i j), hdrawn V E G (k * OrdPal.ordLAt OrdPal.PeriodFn.least c) hDr hdeg hh, fun w => ?_⟩
    · have h0 : 0 < nCls c := Nat.pos_of_ne_zero (NeZero.ne _)
      refine pow_ne_zero _ ?_
      rw [show c0N c = c.entry (repF hr h0) (repF hr h0) from rfl, entry_val he]
      exact D_ne Lf.toPeriodicLift _ _
    · have h0 : 0 < nCls c := Nat.pos_of_ne_zero (NeZero.ne _)
      refine ⟨repF hr h0, Fintype.card E, ?_⟩
      rw [show c0N c = c.entry (repF hr h0) (repF hr h0) from rfl, entry_val he]
    · rw [htab x y, hg1]
    · have key : OrdPal.drawnTabAt OrdPal.PeriodFn.least c (envOf L') G
          (posRep _ (nCls c) fun i => (clsOf Lf.toPeriodicLift hr hc hL' he (w i).1,
            clsOf Lf.toPeriodicLift hr hc hL' he (w i).2)).1
          (posRep _ (nCls c) fun i => (clsOf Lf.toPeriodicLift hr hc hL' he (w i).1,
            clsOf Lf.toPeriodicLift hr hc hL' he (w i).2)).2 =
          star (SymPlGH.Decision.Replica.mixedReplica (OrdPal.ordLAt OrdPal.PeriodFn.least c) (SymPlGH.Decision.Arithmetic.mixedExp (OrdPal.ordLAt OrdPal.PeriodFn.least c))
            (fun p => g ![clsOf Lf.toPeriodicLift hr hc hL' he p.1, clsOf Lf.toPeriodicLift hr hc hL' he p.2]) w) := by
        refine (flat_apply_idx (C := Fin (OrdPal.ordDegAt OrdPal.PeriodFn.least c) → Fin (nCls c)) (m := 2) (n := 0) _
          [fun i => (clsOf Lf.toPeriodicLift hr hc hL' he (w i).1), fun i => (clsOf Lf.toPeriodicLift hr hc hL' he (w i).2)]
          [] rfl rfl).trans ?_
        simp only [twoMarkTab]
        rw [gval_repBy G (fun t C C' => NumC.val (envOf L') (NumC.npow (hN c C C') (OrdPal.ordExpAt OrdPal.PeriodFn.least c t)))
          (fun t v C => NumC.val (envOf L') (momN c (OrdPal.ordExpAt OrdPal.PeriodFn.least c t) (G.degree (.inr v)) C)),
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
theorem cert_43_4_scalar_of {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (L : List ℝ)
    (hb : SymPlGH.Decision.Branch.branchOf c = .ordinaryOdd) (hd : Denotes c (.ordinary P))
    (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L) [NeZero (nCls c)]
    (hsc : ∃ Lf : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y),
      Lf.scale = 1 ∧ SymPlGH.Paper.OddMomentSharp.IsUnitPeriod Lf (OrdPal.ordLAt OrdPal.PeriodFn.least c))
    (Z : Cert (OrdPal.qRAt OrdPal.PeriodFn.least c) (givFM (readG (psiT c (envOf L)) (givT c (envOf L)))))
    (hZ : Z.Sentence (nCls c) (OrdPal.ordLAt OrdPal.PeriodFn.least c))
    (hiso : ∀ n, ((Z.K.enc (Z.XT n)).map fun e => fmul (Z.xc ^ n) (Z.K.ssz e.1) (Z.xc ^ n)
      (fadj (Z.K.ssz e.1) (Z.xc ^ n) e.2) e.2).sum = fid (Z.xc ^ n))
    (hctx : ∀ {n m : ℕ} {f : FM}, GenE Z n m f →
      Z.K.InCtx (Z.K.enc (Z.XT n)) (Z.K.enc (Z.XT m)) (Z.xc ^ n) (Z.xc ^ m) f) :
    (EdgeProblem.ordinary P).FRT ∧
    ∃ π : Fin q → Fin (nCls c), (∀ x, (π x : ℕ) = clsN c x) ∧
      ∀ (k : ℕ) (t : Matrix (Fin q) (Fin q) P.field.K),
        t ∈ SymPlGH.FiniteType.ordinaryExactTables (Matrix.of P.interaction.table) (k * OrdPal.ordLAt OrdPal.PeriodFn.least c) →
        ∃ f : Fin q × Fin q → SymPlGH.Decision.Arithmetic.cycField (OrdPal.ordLAt OrdPal.PeriodFn.least c),
          (∀ x y, P.field.complexEmbedding (t x y) = (f (x, y) : ℂ)) ∧
          ∃ G ∈ Z.V, ∀ w : Fin (SymPlGH.Decision.Arithmetic.mixedPrefix (OrdPal.ordLAt OrdPal.PeriodFn.least c) + 1) → Fin q × Fin q,
            G (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).1
                (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).2 =
              SymPlGH.Decision.Replica.mixedReplica (OrdPal.ordLAt OrdPal.PeriodFn.least c) (SymPlGH.Decision.Arithmetic.mixedExp (OrdPal.ordLAt OrdPal.PeriodFn.least c)) f w := by
  obtain ⟨hfrt, π, hπ, hall⟩ := cert_43_4_of P c L hb hd hS hD Z hZ hiso hctx
  obtain ⟨Lf, hs1, hU⟩ := hsc
  have hl : 0 < OrdPal.ordLAt OrdPal.PeriodFn.least c := by have := (OrdPal.ordLAt_even_one_lt OrdPal.PeriodFn.least c).2; omega
  refine ⟨hfrt, π, hπ, fun k t ht => ?_⟩
  obtain ⟨f, c', -, ⟨x₀, n, rfl⟩, htf, G, hG, hread⟩ := hall k t ht
  have hD0 : P.field.complexEmbedding (P.interaction.table x₀ x₀) ^ OrdPal.ordLAt OrdPal.PeriodFn.least c = 1 := by
    rw [SymPlGH.Paper.OddMomentSharp.entry_rows Lf x₀ x₀, hs1, hU.2.2.1, one_mul, mul_one, ← sq, ← pow_mul,
      mul_comm, pow_mul, hU.2.2.2.1, one_pow]
  have hc : (P.field.complexEmbedding (P.interaction.table x₀ x₀) ^ n) ^ OrdPal.ordLAt OrdPal.PeriodFn.least c = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hD0, one_pow]
  set u : SymPlGH.Decision.Arithmetic.cycField (OrdPal.ordLAt OrdPal.PeriodFn.least c) :=
    ⟨_, SymPlGH.Decision.Arithmetic.mem_cycField hl hc⟩
  refine ⟨fun p => u * f p, fun x y => by rw [htf]; rfl, ?_⟩
  set κ : ℂ := ∏ i, ((SymPlGH.Decision.Arithmetic.cycTwist (OrdPal.ordLAt OrdPal.PeriodFn.least c)
    (SymPlGH.Decision.Arithmetic.mixedExp (OrdPal.ordLAt OrdPal.PeriodFn.least c) i) u : _) : ℂ)
  refine ⟨κ • G, Submodule.smul_mem _ _ hG, fun w => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hread, SymPlGH.Decision.Replica.mixedReplica_apply, SymPlGH.Decision.Replica.mixedReplica_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, IntermediateField.coe_mul]

end SymPlGH.Paper.OddMomentCertificate
