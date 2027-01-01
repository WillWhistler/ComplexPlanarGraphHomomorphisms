module

public import SymPlGH.Paper.Section13LabelTablesInstancesFibreMean
public import SymPlGH.Core.Finite.FinitePowerTableCalibration

/-!
# Complex readings of code legs, and the records as means of readings

The tables of the scheme of Section 17.7 are read in the fibre of the code legs: a table of `n` labels is the value,
at the tuple of labels placed on the legs, of a ray-realized map of code legs at one face label (`complexReadings`), or
the mean of such values over the face labels (`complexMeans`). The readings are complex: nothing is assumed of the
field of their values. They are closed under products (`complexReadings_mul`), their powers are readings again, and
they lie on finitely many lines at every number of labels (`complexReadings_rays_finite`); so the quotient of two
nonzero entries of a reading has finite order and is algebraic (`complexReadings_ratios`). With the loop average a
mean is a reading at one face label (`complexMeans_sub_readings`).

The record of the compiled expression of every input over the fibre tables is a mean of readings
(`recordsMeans_compiled`, `RecordsMeans`): it is the mean table of the diagram that reads the entries of the labelled
template at every face label (`recTupleTagged_eq_meanTable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Scheme

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs SymPlGH.Paper.LabelTables
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open scoped Kronecker BigOperators

section Readings

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (C : CodeFibre Φ D) {d : ℕ} (e : Fin d ≃ Fin D)

/-- **The complex readings of `n` labels at a face label `x`**: the values, at the tuple of labels placed on the legs
through a map of positions, of a ray-realized map of code legs. -/
def complexReadings (x : J₀) (n : ℕ) : Set ((Fin n → Fin d) → ℂ) :=
  {g | ∃ (m : ℕ) (M : Mat F.dim (kWord (ι := ι) m) .empty) (hM : RReal M) (pos : Fin m → Fin n),
    ∀ t, g t = rval C x M hM.mem ((kIdx ι D m).symm (e ∘ t ∘ pos))}

/-- **The complex means of `n` labels**: the means over the face labels of the values of one ray-realized map. -/
def complexMeans (n : ℕ) : Set ((Fin n → Fin d) → ℂ) :=
  {g | ∃ (m : ℕ) (M : Mat F.dim (kWord (ι := ι) m) .empty) (hM : RReal M) (pos : Fin m → Fin n),
    ∀ t, g t = (Fintype.card J₀ : ℂ)⁻¹ * ∑ x : J₀, rval C x M hM.mem ((kIdx ι D m).symm (e ∘ t ∘ pos))}

variable {C e}

/-- The complex readings are closed under products. -/
theorem complexReadings_mul {x : J₀} {n : ℕ} {f g : (Fin n → Fin d) → ℂ} (hf : f ∈ complexReadings C e x n)
    (hg : g ∈ complexReadings C e x n) : (fun a => f a * g a) ∈ complexReadings C e x n := by
  obtain ⟨m, M, hM, pos, hf⟩ := hf
  obtain ⟨m', N, hN, pos', hg⟩ := hg
  obtain ⟨S, hS, hSact⟩ := ptR_split (C := C) (ι := ι) m' m
  have hU : RReal (ofEquiv (Equiv.uniqueProd (Index F.dim (.empty : Word (Option ι))) Unit) :
      Mat F.dim (.tensor .empty .empty) .empty) := RReal.of_diagram (.unitL .empty)
  have hT := (hM.kron hN).comp hU
  refine ⟨m' + m, _, hS.comp hT, appendR pos pos', fun t => ?_⟩
  show f t * g t = _
  rw [hf t, hg t]
  rw [rval_comp x hT.mem hS.mem hSact,
    show ⇑e ∘ t ∘ appendR pos pos' = appendR (⇑e ∘ t ∘ pos) (⇑e ∘ t ∘ pos') from
      (appendR_comp (⇑e ∘ t) pos pos').symm, splitIdx_appendR]
  exact (rval_kron hM.mem hN.mem _ _).symm

/-- The positive powers of a complex reading are complex readings. -/
theorem complexReadings_pow {x : J₀} {n : ℕ} {g : (Fin n → Fin d) → ℂ} (hg : g ∈ complexReadings C e x n) (k : ℕ) :
    g ^ (k + 1) ∈ complexReadings C e x n := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have h := complexReadings_mul ih hg
    rw [pow_succ]
    exact h

variable {O : CodeOps F}

/-- **The complex readings lie on finitely many lines** at every number of labels, when the alphabet has finitely
many rays of diagrams at every boundary: every reading is the fixed reading of a ray-realized state of the fixed
boundary. -/
theorem complexReadings_rays_finite (hO : OpsLiteral C O)
    (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
    (x : J₀) (n : ℕ) : (projectiveRay ℂ '' complexReadings C e x n).Finite := by
  classical
  refine (finite_rays_image (fibreRead C e x n) (fibreValues_finite finite n)).subset (Set.image_mono ?_)
  rintro g ⟨m, M, hM, pos, hg⟩
  obtain ⟨R, hR, hRact⟩ := ptR_reindex (C := C) (ι := ι) hO m n pos
  have hMR := hR.comp hM
  refine ⟨⟨(M * R)ᴴ, F.adjoint_mem hMR.mem⟩, hMR.adj, ?_⟩
  rw [← pairState_eq_fibreRead]
  funext t
  rw [hg t]
  unfold pairState
  rw [dite_eq_left (F.adjoint_mem hMR.mem), ← rval_eq_pair, rval_comp x hM.mem hR.mem hRact,
    Equiv.apply_symm_apply]
  · rfl
  · exact hMR.mem

/-- **The quotients of a complex reading are algebraic**: a complex reading is zero or has, at a point `r` of its
support, quotients `g(s)/g(r)` that are zero or roots of unity. -/
theorem complexReadings_ratios (hO : OpsLiteral C O)
    (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite)
    {x : J₀} {n : ℕ} {g : (Fin n → Fin d) → ℂ} (hg : g ∈ complexReadings C e x n) :
    (∀ t, g t = 0) ∨ ∃ r, g r ≠ 0 ∧ ∀ s, IsAlgebraic ℚ (g s / g r) := by
  by_cases hall : ∀ t, g t = 0
  · exact Or.inl hall
  push Not at hall
  obtain ⟨r, hr⟩ := hall
  refine Or.inr ⟨r, hr, fun s => ?_⟩
  by_cases hs : g s = 0
  · rw [hs, zero_div]
    exact isAlgebraic_zero
  obtain ⟨k, hk, hpow⟩ := finite_power_tables_nonzero_entry_ratio_has_finite_order
    (complexReadings C e x n) (complexReadings_rays_finite hO finite x n) g id 1 Nat.one_pos
    (fun k => g ^ (k + 1)) (fun k => complexReadings_pow hg k)
    (fun k t => by simp only [id_eq, mul_one, Pi.pow_apply]) hs hr
  refine ⟨Polynomial.X ^ k - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero hk 1, ?_⟩
  simp [hpow]

/-- **With the loop average at `x₀`, every mean is a reading at `x₀`.** -/
theorem complexMeans_sub_readings {x₀ : J₀} (hL : SymPlGH.Evaluation.Ordinary.TypedRecord.LoopAverage C x₀) (n : ℕ) :
    complexMeans C e n ⊆ complexReadings C e x₀ n := by
  rintro g ⟨m, M, hM, pos, hg⟩
  obtain ⟨N', hN', hloop⟩ := hL m M hM
  exact ⟨m, N', hN', pos, fun t => by rw [hg t, hloop]⟩

end Readings

/-- **The records of a family of closed expressions are means of readings** over the face labels: at every member
`i`, the record of `E i` over the arrays `mat`, `tag`, as a function of the tuple of tags, is a complex mean. -/
abbrev RecordsMeans {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
    {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (C : CodeFibre Φ Dp) {D : ℕ}
    (e : Fin D ≃ Fin Dp) {nS : ℕ} {S : CouponSignature nS} (dim : Fin nS → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) ℂ)
    (tag : ∀ a, Fin D → Matrix (Fin (dim a)) (Fin (dim a)) ℂ) {Ix : Type} (E : Ix → Expr S [] []) : Prop :=
  ∀ i, (fun z => tupleTagged (E i) (fun ℓ => taggedValue (fun _ => D) dim mat tag (E i) ℓ () ()) z) ∈
    complexMeans C e (tagCount (E i))

section Records

open SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record
  SymPlGH.GHStatement
open SymPlGH.Evaluation.Odd.Record Strand LabelProp SymPlGH.Geometry
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open scoped Matrix

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  [NeZero Tb.letters]
  {N : ℕ} [NeZero N] {W : Type}
  (ρ : CompiledRoles Tb N W) (hN : 0 < N)
  (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges)
      ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (D : ℕ) [NeZero D]
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hcov : ∀ c, ρ.coupon (roleOf c) = c)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (trXL : Bool → J₀ → J₀ → Gl)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {n sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
  (frL : Slot N Tb.letters Tb.signature.coupons → Fin D → Fin D → Fin D → J₀ →
      Matrix (Fin n) (Fin n) L.K)
  (frRL : Slot N Tb.letters Tb.signature.coupons → Fin D → Gl → J₀ → Matrix (Fin n) (Fin n) L.K)
  (frSh : Slot N Tb.letters Tb.signature.coupons → Config D → J₀ → ZMod 2)
  (plainML : Slot N Tb.letters Tb.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) L.K)
    (σc : L.K →+* L.K)
  (par : Fin sd → ZMod 2)
  {ι : Type} {F : Alphabet (Option ι)} {line neutral evenSort : Option ι → Prop}
  {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin Tb.letters → ι) (e : Fin D ≃ Fin Dp)
  -- the coupon maps and the reader families of the fibre tables
  (Pc : Fin Tb.signature.coupons → Prop)
  (gR : ∀ c, Pc c → Mat F.dim (ofList (someL σ') (Tb.signature.input c))
    (ofList (someL σ') (Tb.signature.output c)))
  (hgR : ∀ c h, gR c h ∈ F.homSpan _ _)
  (Rr : ∀ x : Fin Tb.letters, Fin D → ∀ b c : J₀,
    Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ)
  -- the labelled frames of the atoms, the reader projectors and the legs at the fibre family of
  -- the atoms
  (Wf : NonemptyConnectedPublicGraphInput → ∀ x (_ _ : J₀),
    Matrix (Fin (strandDim (d := sd) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Rl : ∀ G, AtomRelL Φ C σ' (L.toMatrixValuePresentation D) L.complexEmbedding e (sOf ρ)
    {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))}
    (tagCount (compiledExprOf ρ hN collect (code G)))
    (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par) (Wf G))
  (Pj Pg : ∀ G (_ : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D)
    (x : Fin Tb.letters), ℕ →
    Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (hPl : ∀ G z x t s s', Pj G z x t s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ
    (someL σ') x s')
  (hPg : ∀ G z x t s s', Pg G z x t s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ
    (someL σ') x s')
  (hRabs : ∀ G z, ReaderAbsorbs (Pj G z)
    (fibreBlkΨ Φ (someL σ') (recFam Φ σ' Pc gR hgR Rr (List.ofFn z))))
  (hRabsG : ∀ G z, ReaderAbsorbs (Pg G z)
    (fibreBlkΨ Φ (someL σ') (recFam Φ σ' Pc gR hgR Rr (List.ofFn z))))
  (hcomm : ∀ G z k, isPlain k = true →
    PlainComm ρ (Pg G z) (fibreBlkΨ Φ (someL σ') (recFam Φ σ' Pc gR hgR Rr (List.ofFn z))) k)
  (hLeg : ∀ G z, ∀ a ∈ compiledAtomsS ρ (stdConfig ρ.words)
    (compiledGroupsOf hN ρ.words collect (code G)),
    (Rl G).Ψ a (tagPointAt ι e z ((Rl G).idx a)) =
      cfgFamily ρ roleOf Φ (someL σ') (Pj G z) (Pg G z) (recFam Φ σ' Pc gR hgR Rr (List.ofFn z)) a)

variable {O : CodeOps F} (hO : OpsLiteral C O) (x₀ : J₀)
  (finite : ∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range
    (F.read' : Diagram F.Gen X Y → _)).Finite)

include hcollect hcode hinj hcov hPl hPg hRabs hRabsG hcomm hLeg eJ Rl hO x₀ finite in
/-- **The record of the compiled expression of an input is a mean of readings** over the face labels: the table `F`
of Theorem 17.23, as it is computed. -/
theorem recordsMeans_compiled :
    RecordsMeans C e (pdim Φ (someL σ')) (recMat Φ σ' (couponGen σ' Pc gR hgR) (rootScale J₀ ρ)) (recTag Φ σ' Rr)
      (fun G => compiledExprOf ρ hN collect (code G)) := by
  intro G
  obtain ⟨Gd, hGd⟩ := recTupleTagged_eq_meanTable ρ hN collect hcollect code hcode D roleOf hcov hinj tagTr lineR
    trXL eJ crd frL frRL frSh plainML σc par Φ C σ' e Pc gR hgR Rr Wf Rl Pj Pg hPl hPg hRabs hRabsG hcomm hLeg hO x₀
    finite G
  refine ⟨Gd.m, Gd.M, Gd.real, Gd.pos, fun z => ?_⟩
  rw [← fibreMeanTable_eq C _ _ e x₀ hO finite Gd z]
  exact hGd z

end Records

end SymPlGH.Paper.Section17Scheme
