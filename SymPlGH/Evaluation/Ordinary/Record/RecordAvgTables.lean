module

public import SymPlGH.Evaluation.Ordinary.Record.RecordAvgFrames
public import SymPlGH.Evaluation.Ordinary.Record.RecordAvgIdentity

/-!
# The averaged record of the fibre tables and the entries of the template

Only the final averaging operation sums that label (Theorem 17.23).

The record of the compiled expression over the tables in the regular coordinates of the fibre (`recMat` with the root
scale, `recTag`) is, at every tuple of tags, the average over the exterior labels of the complex values of the entries
of the labelled template (`recTupleTagged_eq_avg_entries`): the averaged record identity of the tables
(`recTupleTagged_compiledExpr`) meets the entry at a free label (`entryAt_eq_lvalB_fam`) along the fibre family of the
atoms at the tuple.

Tables over the record field are compared with complex tables through the complex embedding: their record maps to the
record of the images of their matrices and tags (`tupleRecord_withData_map`). When the images are the fibre tables,
the record over the record field is the average of the entries (`tupleRecord_eq_avg_of_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs SymPlGH.Geometry
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-! ## Change of the coefficients of the record -/

section Map

variable {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {d : ℕ}

/-- A ring map commutes with reading a function on tags on tuples. -/
theorem tupleTagged_map {K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K') {u v : List (Fin n)}
    (e : Expr S u v) (f : Tags readers e → K) (t : Fin (tagCount e) → Fin d) :
    φ (tupleTagged e f t) = tupleTagged e (fun ℓ => φ (f ℓ)) t := by
  unfold tupleTagged
  split <;> simp_all

variable {Lp L' : PlanarCounting.Statement.ExactFieldPresentation} (T : TypedRecordTables Lp)

/-- **The record of tables on the signature of `T` maps to the record of the images of their matrices and tags.** -/
theorem tupleRecord_withData_map (dim : Fin T.letters → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) L'.K)
    (rd : Fin T.letters → ℕ) (tag : ∀ a, Fin (rd a) → Matrix (Fin (dim a)) (Fin (dim a)) L'.K)
    (complete : ∀ a, ∑ i, tag a i = 1) (e : Expr T.signature [] []) (t : Fin (tagCount e) → Fin d) :
    L'.complexEmbedding ((T.withData dim mat rd tag complete).tupleRecord e t) =
      tupleTagged e (fun ℓ => taggedValue rd dim (fun k => (mat k).map L'.complexEmbedding)
        (fun a i => (tag a i).map L'.complexEmbedding) e ℓ () ()) t := by
  show L'.complexEmbedding (tupleTagged (readers := rd) e (fun ℓ => taggedValue rd dim mat tag e ℓ () ()) t) = _
  rw [tupleTagged_map]
  congr 1
  funext ℓ
  rw [taggedValue_map rd L'.complexEmbedding mat tag e ℓ]
  rfl

end Map

namespace Ribbon

/-! ## The averaged record of the fibre tables -/

section Fibre

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} [NeZero Tb.letters]
  {N : ℕ} [NeZero N] {W : Type}
  (ρ : CompiledRoles Tb N W) (hN : 0 < N)
  (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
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
  (plainML : Slot N Tb.letters Tb.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) L.K) (σc : L.K →+* L.K)
  (par : Fin sd → ZMod 2)
  {ι : Type} {F : Alphabet (Option ι)} {line neutral evenSort : Option ι → Prop}
  {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin Tb.letters → ι) (e : Fin D ≃ Fin Dp)
  -- the coupon maps and the reader families of the fibre tables
  (Pc : Fin Tb.signature.coupons → Prop)
  (gR : ∀ c, Pc c → Mat F.dim (ofList (someL σ') (Tb.signature.input c)) (ofList (someL σ') (Tb.signature.output c)))
  (hgR : ∀ c h, gR c h ∈ F.homSpan _ _)
  (Rr : ∀ x : Fin Tb.letters, Fin D → ∀ b c : J₀,
    Matrix (Φ.Idx (.letter (someL σ' x)) b c) (Φ.Idx (.letter (someL σ' x)) b c) ℂ)
  -- the labelled frames of the atoms, the reader projectors and the legs at the fibre family of the atoms
  (Wf : NonemptyConnectedPublicGraphInput → ∀ x (_ _ : J₀),
    Matrix (Fin (strandDim (d := sd) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Rl : ∀ G, AtomRelL Φ C σ' (L.toMatrixValuePresentation D) L.complexEmbedding e (sOf ρ)
    {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))}
    (tagCount (compiledExprOf ρ hN collect (code G)))
    (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par) (Wf G))
  (Pj Pg : ∀ G (_ : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : Fin Tb.letters), ℕ →
    Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (hPl : ∀ G z x t s s', Pj G z x t s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
  (hPg : ∀ G z x t s s', Pg G z x t s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
  (hRabs : ∀ G z, ReaderAbsorbs (Pj G z) (fibreBlkΨ Φ (someL σ') (recFam Φ σ' Pc gR hgR Rr (List.ofFn z))))
  (hRabsG : ∀ G z, ReaderAbsorbs (Pg G z) (fibreBlkΨ Φ (someL σ') (recFam Φ σ' Pc gR hgR Rr (List.ofFn z))))
  (hcomm : ∀ G z k, isPlain k = true →
    PlainComm ρ (Pg G z) (fibreBlkΨ Φ (someL σ') (recFam Φ σ' Pc gR hgR Rr (List.ofFn z))) k)
  (hLeg : ∀ G z, ∀ a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)),
    (Rl G).Ψ a (tagPointAt ι e z ((Rl G).idx a)) =
      cfgFamily ρ roleOf Φ (someL σ') (Pj G z) (Pg G z) (recFam Φ σ' Pc gR hgR Rr (List.ofFn z)) a)

include hcollect hcode hinj hcov hPl hPg hRabs hRabsG hcomm hLeg in
/-- **The record of the fibre tables is the average of the entries**: at every tuple of tags the
record of the compiled expression over the tables in the regular coordinates of the fibre is the average over the
exterior labels of the complex values of the entries of the labelled template. -/
theorem recTupleTagged_eq_avg_entries (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) :
    tupleTagged (compiledExprOf ρ hN collect (code G))
        (fun ℓ => taggedValue (fun _ => D) (pdim Φ (someL σ'))
          (recMat Φ σ' (couponGen σ' Pc gR hgR) (rootScale J₀ ρ)) (recTag Φ σ' Rr)
          (compiledExprOf ρ hN collect (code G)) ℓ () ()) z =
      (Fintype.card J₀ : ℂ)⁻¹ *
        ∑ x : J₀, L.complexEmbedding
          (entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) := by
  have hns := noSource_compiledRest ρ _ (admissible_compiledGroupsOf hN ρ.words collect (code G))
  refine (recTupleTagged_compiledExpr Φ σ' Pc gR hgR Rr ρ (stdConfig ρ.words)
    (compiledGroupsOf hN ρ.words collect (code G)) hns z).trans ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun x _ => (entryAt_eq_lvalB_fam ρ hN collect hcollect code hcode D roleOf hcov hinj tagTr
    lineR trXL eJ crd frL frRL frSh plainML σc par Φ C σ' e Wf Rl (fun _ z => recFam Φ σ' Pc gR hgR Rr (List.ofFn z))
    Pj Pg hPl hPg hRabs hRabsG hcomm hLeg G z x).symm

end Fibre

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
