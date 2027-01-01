module

public import SymPlGH.Decision.Even.Exist.EvenCertAtFRT
public import SymPlGH.Decision.Even.Open.EvenMovesAt
public import SymPlGH.Decision.Even.Open.SeedTwist
public import SymPlGH.Decision.Even.CertSound
public import SymPlGH.Decision.Even.CertValid

/-!
# Finite type provides a wire system with base vectors

The even evaluator reads a *kit* (`OpenKit`): colours with the Hadamard matrix of the hosts, the
dimensions of the old letters (the wires), the passages of the two strands through them, and the
decoders (the readouts) of the two shores. Its moves use the kit only through three groups of laws:

* `KitLaws`: the hosts form a Hadamard matrix; the passages are magic arrays with the mate law; the
  decoders have their own and their opposite squares; every word of letters has the source cube;
* `WhiteLaws`: the normal form of the old content, the vacua of the banks (the base vectors) plane
  and passing the opposite strand, the emitted states plane at the hubs of both shores, the folded
  emission;
* `ClosedPlane`: closed trees of one shore are plane maps.

Together with the laws of the entrance (`Cert.EntLaws`: the root of unity `ζ` and the replica of the
edge, the gauges, the matched law of the class vectors and the edge coupon) these are a wire system
with base vectors.

`wireSystem_of_primary` (14.15): for the outcome `P` of the primary analysis of a sorted sheet whose
cyclic datum has finite raw type, there is such a kit, with all these laws, whose Hadamard matrix
is, under an embedding `ι` of the field of the cyclic datum into `ℂ`, the mixed replica of the
two-power Hadamard table `C` of `P` at the digit exponents `(1, 1, 1, 3)`:
`H(x, y) = ι (∏_i C(x_i, y_i)^{λ_i})`, where `x_i` and `y_i` are the base-`n` digits of the colours
(`Cert.replicaBlock`).

The kit is the one of the certificate constructed at finite raw type (`exists_frame_of_primary`, the
same assertion in certified form): its true sentence supplies the matrices of the shape
(`Shape.listed_slot_of_compileV`), and the laws are those of a passing certificate
(`kitLaws_of_cert`, `whiteLaws_cert`, `whiteLaws_zero`, `closedPlane_cert`, `closedPlane_zero`,
`Cert.entLaws_of_moreT`, `exists_twist`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.WireSystem

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Compile
  SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.TwoSorted PlanarCounting.Statement
open SymPlGH.Decision.Even SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)
open SymPlGH.Decision.Even (PlaneMaps)

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- **The laws of a wire system with base vectors at a passing certificate**: at a certificate
passing the even checks with a true augmented sentence, the kit read from the matrices of the
sentence satisfies the laws of the kit, the white laws, the planarity of closed trees and the laws
of the entrance, and its Hadamard matrix is the Hadamard slot of the sentence. -/
theorem wireSystem_of_cert {c : SheetCode} {d : CycCode} {s : Shape} {L : List ℝ}
    (hv : Cert.evenValid Cert.moreQ c (some d) s = true)
    (hh : ((evenAug s (Cert.layOf s)).compileV []).Holds (SymPlGH.Decision.RealTest.envOf L)) :
    ∃ (A : ℕ → FM) (L' : List ℝ), (evenAug s (Cert.layOf s)).Lits L' A ∧
      (evenAug s (Cert.layOf s)).Extra A ∧
      ∃ (PM : PlaneMaps (Cert.rolesOf s).dim ℂ)
        (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop),
        KitLaws (kitOf s (Cert.layOf s) A (Cert.rolesOf s))
          (List.range (Cert.rolesOf s).letters.length)
            (decsOf (Cert.rolesOf s)) ∧
          WhiteLaws (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (decsOf (Cert.rolesOf s)) PM
            (certBank (Cert.bankRolesOf s)) (certVac (Cert.bankRolesOf s)
              ((evenAug s (Cert.layOf s)).mat A))
            GenMap ∧
          ClosedPlane (kitOf s (Cert.layOf s) A (Cert.rolesOf s))
            (List.range (Cert.rolesOf s).letters.length)
            (decsOf (Cert.rolesOf s)) PM ∧
          Cert.EntLaws s (Cert.layOf s) (Cert.rolesOf s) (Cert.entRolesOf s) A d.1
            d.2.2.1 d.2.2.2.1 := by
  obtain ⟨hok, hact, -, -⟩ := Cert.evenValid_struct hv
  obtain ⟨A, -, hl, hEx, ha, -, hD, hlist, -⟩ :=
    SymPlGH.Decision.Even.Shape.listed_slot_of_compileV _ [] L hh
  have hs := Cert.scalarRef_of_lits hok.kdim hact hl
  have hKL := kitLaws_of_cert (evenValid_moreT_of_moreQ' hv) hl hEx
  have hEnt := Cert.entLaws_of_moreT (evenValid_moreT_of_moreQ' hv) hl hEx
  refine ⟨A, L, hl, hEx, ?_⟩
  rcases Nat.eq_zero_or_pos s.nrem with h0 | hpos
  · exact ⟨_, _, hKL, whiteLaws_zero hv hl hEx ha hs hok h0,
      closedPlane_zero hv hl hEx ha hs hok h0, hEnt⟩
  · exact ⟨_, _, hKL, whiteLaws_cert hv hl hEx ha hD hlist hs hok hpos,
      closedPlane_cert hv hl hEx ha hD hlist hs hok hpos, hEnt⟩

/-- The wire system of a passing certificate of the outcome `P`, at any shape. -/
theorem wireSystem_of_primaryCert (c : SheetCode) {w : PrimCert} {P : PrimaryData F B}
    (hm : CertMatches w P)
    {s₀ : Shape} {L : List ℝ}
    (hv : Cert.evenValid Cert.moreQ c (some (cycData w.couponExponent w.period w.t w.n w.cExp
      w.moments)) s₀ = true)
    (hh : ((evenAug s₀ (Cert.layOf s₀)).compileV []).Holds (SymPlGH.Decision.RealTest.envOf L)) :
    ∃ (s : Shape) (A : ℕ → FM) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
      (PM : PlaneMaps Kt.dim ℂ) (bank : Bool → Letter → Prop) (vac : Letter → ℕ → ℂ)
      (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) (ι : P.cyclic.field.K →+* ℂ),
      KitLaws Kt letters decs ∧ WhiteLaws Kt decs PM bank vac GenMap ∧
        ClosedPlane Kt letters decs PM ∧
        Cert.EntLaws s (Cert.layOf s) (Cert.rolesOf s) (Cert.entRolesOf s) A w.t w.n w.cExp ∧
        ∀ x y : Fin Kt.q, Kt.H x y = ι (Cert.replicaBlock P x.val y.val) := by
  obtain ⟨A, L', hl, hEx, PM, GenMap, hKL, hWL, hCP, hEnt⟩ := wireSystem_of_cert hv hh
  obtain ⟨ι, hι, -⟩ := exists_twist hm hv hl hEx
  exact ⟨s₀, A, _, _, _, PM, _, _, GenMap, ι, hKL, hWL, hCP, hEnt, fun x y =>
    hι x.val y.val x.isLt y.isLt⟩

/-- **Finite type provides a wire system with base vectors** (14.15): for the outcome `P` of the
primary analysis of a sorted sheet, described by the primary certificate `w`, whose cyclic datum has
finite raw type, there are a kit `Kt` with old letters `letters` and decoders `decs`, plane maps
`PM`, banks `bank` with vacua `vac` (the base vectors) and generated maps `GenMap`, satisfying the
laws of the kit, the white laws, the planarity of closed trees and the laws of the entrance (of a
shape `s` read at matrices `A`), whose Hadamard matrix is, under an embedding `ι` of the field of
the cyclic datum, the mixed replica of the two-power table of `P` at the digit exponents
`(1, 1, 1, 3)`. -/
theorem wireSystem_of_primary (c : SheetCode) {w : PrimCert} {P : PrimaryData F B}
    (hm : CertMatches w P)
    (raw : P.cyclic.HasFiniteRawType) :
    ∃ (s : Shape) (A : ℕ → FM) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
      (PM : PlaneMaps Kt.dim ℂ) (bank : Bool → Letter → Prop) (vac : Letter → ℕ → ℂ)
      (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) (ι : P.cyclic.field.K →+* ℂ),
      KitLaws Kt letters decs ∧ WhiteLaws Kt decs PM bank vac GenMap ∧
        ClosedPlane Kt letters decs PM ∧
        Cert.EntLaws s (Cert.layOf s) (Cert.rolesOf s) (Cert.entRolesOf s) A w.t w.n w.cExp ∧
        ∀ x y : Fin Kt.q, Kt.H x y = ι (Cert.replicaBlock P x.val y.val) := by
  obtain ⟨Fr, -, -, -, hval⟩ := SymPlGH.Decision.Even.Exist.exists_frame_of_primary c hm raw
  generalize Fr.parts.shape Cert.moreQ c (some
    (cycData w.couponExponent w.period w.t w.n w.cExp w.moments)) = s₀
    at hval
  obtain ⟨hv, hh⟩ := hval []
  exact wireSystem_of_primaryCert c hm hv hh

end SymPlGH.Paper.WireSystem
