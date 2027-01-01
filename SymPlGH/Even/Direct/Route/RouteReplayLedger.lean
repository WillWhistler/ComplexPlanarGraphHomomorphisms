module

public import SymPlGH.Even.Direct.Route.RoutePrefixMoves
public import SymPlGH.Even.Direct.Table.TableScaleFactors
public import SymPlGH.Even.Direct.RecordBankLedgers
public import SymPlGH.Even.Direct.Tag3.Tag3Scale
public import SymPlGH.Even.Direct.Route.RouteTypingAt

/-!
# The replay ledger of the route

Lemma 14.37 (Section 14: the group `S_D ⊂ 𝔽^×` of the fixed constants), with Section 14.

The unit of the flagged vacuum of a current is its strand scale (`EvenTableLetters.vacUnit_eq_strandScale`): both
relate the flagged vacuum to the row sums of the coordinates of the letter of the current, and the vacuum has a nonzero
entry; so it is a value of the field of the datum (`EvenTableLetters.vacUnit_field`). The scales of the folded
extraction of the table of the route (`routeExtraction`) are finitely many values of the field of the datum
(`EvenTableInputs.tableScaleFactors_field`, `EvenTableLetters.strandScale_field`), and so is `q`. Their preimages are
values of one faithful S-unit ledger over the field of the datum (`exists_sUnitLedger_of_finite`). The replay ledger of
the route (`RouteReplayLedger`) is such a ledger with the ledgers of the strand scales of the bank currents, of the
adjoint product scales, of `q` and of the scales of the vacua (`CoreProg.ScaleLedgers.Correct`): the transport scale of
a vacuum through a word is the quotient of the strand scales of its current and of the transported current (Section 14),
the ledgers are looked up at the letters of the bank currents, and the scale of a vacuum, the strand scale of its
current (`routeExtraction_vacScale`), at its label. Every scale factor of the extraction is the value of a ledger, so
the scale factors have ledgers with bounded exponents (`RouteReplayLedger.factors_rep`), and the ledger of `q` has the
value `q` (`RouteReplayLedger.hq`, `RouteReplayLedger.hqr`). Such a ledger exists at every number of the record arity
(`routeReplayLedger_nonempty`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.UnitEquation SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.Record.Direct.CoreProg
open scoped NumberField

/-! ## The unit of the flagged vacuum -/

namespace EvenTableLetters

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (E : EvenTableLetters D DL DR C)

/-- **The unit of the flagged vacuum of a current is its strand scale** (Section 14): both units relate the
flagged vacuum of the current to the row sums of the coordinates of its letter, and the flagged vacuum has a nonzero
entry. -/
theorem vacUnit_eq_strandScale (s : Bool) (M : TableBank DL DR s) :
    E.vacUnit s M = E.strandScale s (E.bankN s M) := by
  have key : ∀ a, a < E.dim (E.bankN s M) →
      E.strandVacuum s M [a] = (E.vacUnit s M : E.K.K) * E.strandRow s (E.bankN s M) a := by
    unfold strandRow
    have e := fun (a : ℕ) (w : Fin q) => E.strandCoord_fin s M a (Classical.arbitrary (Fin q)) w
    simp only [e]
    cases s
    · exact fun a ha => E.vacUnit_spec_false M a ha _
    · exact fun a ha => E.vacUnit_spec_true M a ha _
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : Fin (E.dim (E.bankN s M)), E.strandVacuum s M [n₀.val] ≠ 0 := by
    cases s
    · exact E.vacStateL_exists_ne M
    · exact E.vacStateR_exists_ne M
  have h₁ := key n₀.val n₀.isLt
  have h₂ := E.strandVac_row s (E.bankN s M) ⟨M, rfl⟩ n₀.val n₀.isLt
  rw [E.strandVac_bankN] at h₂
  have hr : E.strandRow s (E.bankN s M) n₀.val ≠ 0 := fun h => hn₀ (by rw [h₁, h, mul_zero])
  exact Units.ext (mul_right_cancel₀ hr (h₁.symm.trans h₂))

end EvenTableLetters

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The folded extraction of the table of the route** (for Lemma 14.13). -/
abbrev routeExtraction : (routeTable X (routeTyping X)).FoldedExtraction :=
  (routeTableInputs X).tableFoldedExtraction X.fixed X.finite (route_fd X) (routeTyping X) rfl

/-- The field of the datum in the field of the letters of the route, read on the field of the record. -/
abbrev routeIota (d : ℕ) : Fld D d →+* (routeLetters X).K.K := (routeLettersι X).toRingHom

variable (d : ℕ) [NumberField (Fld D d)]

/-- **The replay ledger of the route** (Lemma 14.37): a faithful S-unit ledger over the field of the datum with
the ledgers of the strand scales of the bank currents, of the adjoint product scales, of `q` and of the scales of the
vacua of the folded extraction of the table of the route, every scale factor of the extraction being the value of a
ledger. -/
structure RouteReplayLedger where
  S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d)))
  finiteS : S.Finite
  G : Type
  [group : CommGroup G]
  [torsion : Fintype (CommGroup.torsion G)]
  k : ℕ
  embedding : ScalarLedger G k →* S.unit (Fld D d)
  faithful : Function.Injective embedding
  lt : ScaleLedgers G k
  correct : lt.Correct (routeExtraction X) (routeLedgerVal S embedding (routeIota X d))
  factors : ∀ φ ∈ (routeExtraction X).scaleFactors, ∃ g, routeLedgerVal S embedding (routeIota X d) g = φ

namespace RouteReplayLedger

attribute [instance] RouteReplayLedger.group RouteReplayLedger.torsion

variable {X d} (Rl : RouteReplayLedger X d)

/-- **The ledger of `q` has the value `q`.** -/
theorem hq : ((routeTable X (routeTyping X)).q : (routeLetters X).K.K) =
    routeLedgerVal Rl.S Rl.embedding (routeIota X d) Rl.lt.q :=
  Rl.correct.q

/-- **`q` is the value of a ledger whose exponents are at most those of the ledger of `q`.** -/
theorem hqr : LedgerRep (routeLedgerVal Rl.S Rl.embedding (routeIota X d)) (ledgerMagnitude Rl.lt.q)
    ((routeTable X (routeTyping X)).q : (routeLetters X).K.K) :=
  ⟨Rl.lt.q, Rl.hq.symm, le_rfl⟩

/-- **The scale factors of the extraction are values of ledgers with a common bound on their exponents.** -/
theorem factors_rep : ∃ Cx, (routeExtraction X).FactorsRep (routeLedgerVal Rl.S Rl.embedding (routeIota X d)) Cx :=
  (routeExtraction X).factorsRep_of_finite
    ((routeTableInputs X).tableScaleFactors_finite (route_fd X) (routeTyping X) rfl) Rl.factors

end RouteReplayLedger

/-! ## The existence of the replay ledger -/

/-- The letters of the bank currents of the route with their shores. -/
def routeStrandKeys : List (Bool × ℕ) :=
  (Finset.univ : Finset (Σ s, TableBank DL DR s)).toList.map fun p => (p.1, (routeLetters X).bankN p.1 p.2)

/-- The pairs of letters of two currents of one bank of the route. -/
def routeAdjointKeys : List (ℕ × ℕ) :=
  (Finset.univ : Finset (Σ s, TableBank DL DR s × TableBank DL DR s)).toList.map fun p =>
    ((routeLetters X).bankN p.1 p.2.1, (routeLetters X).bankN p.1 p.2.2)

/-- The strand keys of the bank letters are listed. -/
theorem mem_routeStrandKeys (s : Bool) (M : TableBank DL DR s) :
    (s, (routeLetters X).bankN s M) ∈ routeStrandKeys X :=
  List.mem_map.mpr ⟨⟨s, M⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

/-- The adjoint keys of pairs of bank letters are listed. -/
theorem mem_routeAdjointKeys (s : Bool) (A B : TableBank DL DR s) :
    ((routeLetters X).bankN s A, (routeLetters X).bankN s B) ∈ routeAdjointKeys X :=
  List.mem_map.mpr ⟨⟨s, A, B⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

/-- The vacuum labels of the table of the route, of both shores. -/
def routeVacKeys : List ℕ := (routeTable X (routeTyping X)).vacua true ++ (routeTable X (routeTyping X)).vacua false

/-- The vacua of the route table are listed vacuum keys. -/
theorem mem_routeVacKeys {s : Bool} {ω : ℕ} (hω : ω ∈ (routeTable X (routeTyping X)).vacua s) :
    ω ∈ routeVacKeys X := by
  cases s
  · exact List.mem_append_right _ hω
  · exact List.mem_append_left _ hω

/-- **The scale of a vacuum is the strand scale of its current** (for Lemma 14.13). -/
theorem routeExtraction_vacScale {s : Bool} {ω : ℕ} (hω : ω ∈ (routeTable X (routeTyping X)).vacua s) :
    ∃ M : TableBank DL DR s,
      (routeExtraction X).vacScale ω = (routeLetters X).strandScale s ((routeLetters X).bankN s M) := by
  obtain ⟨M, rfl⟩ := EvenTableInputs.exists_vacuum_of_mem_vacua (I := routeTableInputs X) (route_fd X) (routeTyping X) hω
  exact ⟨M, ((routeTableInputs X).foldVacScale_vacuum s M).trans ((routeLetters X).vacUnit_eq_strandScale s M)⟩

/-- **The scales of the route read in the field of the letters**: the scale factors of the extraction, the strand
scales of the bank currents and `q`. -/
def routeScales : Set (routeLetters X).K.K :=
  (routeExtraction X).scaleFactors ∪
    Set.range (fun p : Σ s, TableBank DL DR s =>
      (((routeLetters X).strandScale p.1 ((routeLetters X).bankN p.1 p.2) : (routeLetters X).K.Kˣ) :
        (routeLetters X).K.K)) ∪
    {((routeTable X (routeTyping X)).q : (routeLetters X).K.K)}

/-- The route scales are finite. -/
theorem routeScales_finite : (routeScales X).Finite :=
  (((routeTableInputs X).tableScaleFactors_finite (route_fd X) (routeTyping X) rfl).union
    (Set.finite_range _)).union (Set.finite_singleton _)

/-- **Every scale of the route is the value of a nonzero element of the field of the datum.** -/
theorem routeScales_field : ∀ φ ∈ routeScales X, ∃ z : Fld D d, z ≠ 0 ∧ routeIota X d z = φ := by
  have hι : ∀ z : D.presentation.field.K, (routeLetters X).ι z = (routeLettersι X).toRingHom z :=
    fun z => congrArg (fun f : D.presentation.field.K →+* (routeLetters X).K.K => f z) (routeLetters_ι X)
  rintro φ ((hφ | ⟨p, rfl⟩) | hφ)
  · obtain ⟨z, hz, e⟩ := (routeTableInputs X).tableScaleFactors_field (route_fd X) (routeTyping X) rfl φ hφ
    exact ⟨z, hz, (hι z).symm.trans e⟩
  · obtain ⟨z, hz, e⟩ := (routeLetters X).strandScale_field p.1 ((routeLetters X).bankN p.1 p.2)
    exact ⟨z, hz, (hι z).symm.trans e.symm⟩
  · rw [Set.mem_singleton_iff] at hφ
    subst hφ
    exact ⟨(q : Fld D d), Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr inferInstance).ne',
      map_natCast (routeIota X d) q⟩

/-- The route scales are nonzero. -/
theorem routeScales_ne_zero : ∀ φ ∈ routeScales X, φ ≠ 0 := by
  rintro φ (((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hφ)
  · exact Units.ne_zero _
  · exact Units.ne_zero _
  · exact Units.ne_zero _
  · rw [Set.mem_singleton_iff] at hφ
    subst hφ
    intro h
    apply (Fin.pos_iff_nonempty.mpr (inferInstance : Nonempty (Fin q))).ne'
    have h' : algebraMap ℚ (routeLetters X).K.K (q : ℚ) = algebraMap ℚ (routeLetters X).K.K 0 := by
      rw [map_natCast, map_zero]
      exact h
    exact_mod_cast (algebraMap ℚ (routeLetters X).K.K).injective h'

/-- **The replay ledger of the route exists** (for Lemma 14.13): at every number of the record
arity, the preimages of the
scales of the route are values of one faithful S-unit ledger over the field of the datum, and the ledgers of the strand
scales of the bank currents, of the adjoint product scales, of `q` and of the scales of the vacua are those of the
extraction. -/
theorem routeReplayLedger_nonempty : Nonempty (RouteReplayLedger X d) := by
  classical
  set ι := routeIota X d
  set F : Set (Fld D d) := ι ⁻¹' routeScales X with hFdef
  have hF : F.Finite := (routeScales_finite X).preimage (Set.injOn_of_injective ι.injective)
  have h0 : (0 : Fld D d) ∉ F := fun h => routeScales_ne_zero X (ι 0) h (map_zero ι)
  obtain ⟨S, hS, G, _, _, k, emb, inj, hmem⟩ := exists_sUnitLedger_of_finite (Fld D d) F hF h0
  have hval : ∀ φ ∈ routeScales X, ∃ g : ScalarLedger G k, routeLedgerVal S emb ι g = φ := by
    intro φ hφ
    obtain ⟨z, -, e⟩ := routeScales_field X d φ hφ
    obtain ⟨g, hg⟩ := hmem z (show ι z ∈ routeScales X by rw [e]; exact hφ)
    exact ⟨g, by rw [routeLedgerVal_apply, ← e]; exact congrArg ι hg⟩
  -- the ledgers of the strand scales, the adjoint product scales and `q`
  have hS' : ∀ a : Bool × ℕ, ∃ g : ScalarLedger G k, a ∈ routeStrandKeys X →
      routeLedgerVal S emb ι g = (((routeLetters X).strandScale a.1 a.2 : (routeLetters X).K.Kˣ) :
        (routeLetters X).K.K) := by
    intro a
    by_cases ha : a ∈ routeStrandKeys X
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨g, hg⟩ := hval _ (Or.inl (Or.inr ⟨p, rfl⟩))
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h ha⟩
  have hA' : ∀ a : ℕ × ℕ, ∃ g : ScalarLedger G k,
      routeLedgerVal S emb ι g = (((routeExtraction X).productAdjointScale a.1 a.2 : (routeLetters X).K.Kˣ) :
        (routeLetters X).K.K) :=
    fun a => hval _ (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩)))
  obtain ⟨gq, hgq⟩ := hval _ (Or.inr rfl)
  -- the scale of the vacuum of a current is its strand scale
  have hV' : ∀ ω : ℕ, ∃ g : ScalarLedger G k, ω ∈ routeVacKeys X →
      routeLedgerVal S emb ι g = (((routeExtraction X).vacScale ω : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) := by
    intro ω
    by_cases hω : ω ∈ routeVacKeys X
    · obtain ⟨s, hs⟩ : ∃ s, ω ∈ (routeTable X (routeTyping X)).vacua s := by
        rcases List.mem_append.mp hω with h | h
        · exact ⟨true, h⟩
        · exact ⟨false, h⟩
      obtain ⟨M, hM⟩ := routeExtraction_vacScale X hs
      obtain ⟨g, hg⟩ := hval _ (Or.inl (Or.inr ⟨⟨s, M⟩, rfl⟩))
      exact ⟨g, fun _ => hg.trans (congrArg Units.val hM.symm)⟩
    · exact ⟨1, fun h => absurd h hω⟩
  set gS : Bool × ℕ → ScalarLedger G k := fun a => (hS' a).choose
  set gA : ℕ × ℕ → ScalarLedger G k := fun a => (hA' a).choose
  set gV : ℕ → ScalarLedger G k := fun ω => (hV' ω).choose
  have egS : ∀ a ∈ routeStrandKeys X, routeLedgerVal S emb ι (gS a) =
      (((routeLetters X).strandScale a.1 a.2 : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) :=
    fun a ha => (hS' a).choose_spec ha
  have egA : ∀ a, routeLedgerVal S emb ι (gA a) =
      (((routeExtraction X).productAdjointScale a.1 a.2 : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) :=
    fun a => (hA' a).choose_spec
  have egV : ∀ ω ∈ routeVacKeys X, routeLedgerVal S emb ι (gV ω) =
      (((routeExtraction X).vacScale ω : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) :=
    fun ω hω => (hV' ω).choose_spec hω
  let lt : ScaleLedgers G k :=
    ⟨(routeStrandKeys X).map fun a => (a, gS a), (routeAdjointKeys X).map fun a => (a, gA a), gq,
      (routeVacKeys X).map fun ω => (ω, gV ω)⟩
  have strandOf_eq : ∀ a ∈ routeStrandKeys X, lt.strandOf a.1 a.2 = gS a := by
    intro a ha
    simp only [ScaleLedgers.strandOf, lt]
    rw [List.lookup_graph _ ha, Option.getD_some]
  have adjointOf_eq : ∀ a ∈ routeAdjointKeys X, lt.adjointOf a.1 a.2 = gA a := by
    intro a ha
    simp only [ScaleLedgers.adjointOf, lt]
    rw [List.lookup_graph _ ha, Option.getD_some]
  have vacScaleOf_eq : ∀ ω ∈ routeVacKeys X, lt.vacScaleOf ω = gV ω := by
    intro ω hω
    simp only [ScaleLedgers.vacScaleOf, lt]
    rw [List.lookup_graph _ hω, Option.getD_some]
  refine ⟨⟨S, hS, G, k, emb, inj, lt, ⟨?_, ?_, hgq.symm, ?_⟩, fun φ hφ => hval φ (Or.inl (Or.inl hφ))⟩⟩
  · -- the transport scale of a vacuum: the quotient of the strand scales of its current and of the transported current
    intro s ω hω Xw _ _
    obtain ⟨M, rfl⟩ := EvenTableInputs.exists_vacuum_of_mem_vacua (I := routeTableInputs X) (route_fd X) (routeTyping X)
      hω
    rw [(routeTableInputs X).tableFoldedExtraction_vacLetter X.fixed X.finite (route_fd X) (routeTyping X) rfl s M]
    obtain ⟨B, hB⟩ := (routeLetters X).trW_strandBank s Xw ((routeLetters X).bankN s M) ⟨M, rfl⟩
    have h₁ := mem_routeStrandKeys X s M
    have h₂ : (s, (routeExtraction X).transported Xw ((routeLetters X).bankN s M)) ∈ routeStrandKeys X := by
      have e : (routeExtraction X).transported Xw ((routeLetters X).bankN s M) = (routeLetters X).bankN s B := hB.symm
      rw [e]
      exact mem_routeStrandKeys X s B
    rw [strandOf_eq _ h₁, strandOf_eq _ h₂, egS _ h₁, egS _ h₂]
    change (((routeLetters X).transportScaleOf Xw ((routeLetters X).bankN s M) : (routeLetters X).K.Kˣ) :
      (routeLetters X).K.K) = _
    rw [(routeLetters X).transportScaleOf_bankN Xw s M, Units.val_mul, Units.val_inv_eq_inv_val]
    rfl
  · -- the adjoint product scale of two vacua of one shore is the ledger of the letters of their currents
    intro s ω₁ hω₁ ω₂ hω₂
    obtain ⟨A, rfl⟩ := EvenTableInputs.exists_vacuum_of_mem_vacua (I := routeTableInputs X) (route_fd X) (routeTyping X)
      hω₁
    obtain ⟨B, rfl⟩ := EvenTableInputs.exists_vacuum_of_mem_vacua (I := routeTableInputs X) (route_fd X) (routeTyping X)
      hω₂
    rw [(routeTableInputs X).tableFoldedExtraction_vacLetter X.fixed X.finite (route_fd X) (routeTyping X) rfl s A,
      (routeTableInputs X).tableFoldedExtraction_vacLetter X.fixed X.finite (route_fd X) (routeTyping X) rfl s B]
    have h := mem_routeAdjointKeys X s A B
    rw [adjointOf_eq _ h, egA]
  · -- the scale of a vacuum is the ledger of its label
    intro s ω hω
    have h := mem_routeVacKeys X hω
    rw [vacScaleOf_eq _ h, egV _ h]

/-- **The replay ledger of the route** at a number of the record arity, by choice. -/
def routeReplayLedger : RouteReplayLedger X d := Classical.choice (routeReplayLedger_nonempty X d)

end Route

end SymPlGH.Record.Direct
