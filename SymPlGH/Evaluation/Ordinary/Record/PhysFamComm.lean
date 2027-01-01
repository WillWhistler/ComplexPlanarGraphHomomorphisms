module

public import SymPlGH.Evaluation.Ordinary.Record.PhysPlainComm
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LegPositions

/-!
# The families of the collected blocks commute with the reader projectors

See Lemmas 17.27 and 17.8.

A map of a coupon satisfies the law of the controlled projectors at two positions when, beside the identity of the
code, it takes the controlled projector at the first position of its input word to the controlled projector at the
second position of its output word, both with their code legs routed to the right end of the words (`legAt`); the law
passes to the maps of the coupons at their atoms (`legLaw_couponAtomMap`). A plain role reading one sort port on each
side, whose family at the atoms of its coupon is the fibre of that map, commutes with the projectors of its sort ports
at every pair of outer labels when the projectors keep the labels and their blocks on the sort letters, read through
the letter columns, are the components of the controlled projectors at the opened point of the tag
(`famComm_of_legLaw`): on the fibres of the words these projectors are the operators at the positions of the sort
ports (`kronAt_conj_posOp_single`), with which the map commutes (`comm_of_legLaw`).

On the physical record tables the law of a coupon at the correct parity is `PhysLegLaw`, and on a sort letter the
blocks of the reader projector at a tag are the components of the controlled projector of the letter at the opened
point of the tag (`letterCol_physPj`). So the families of the collected blocks, the sort letter alone on the input and
after the lines on the output, commute with the reader projectors of their sort ports when their coupons satisfy the
law there (`phys_blk_f`). A collected block whose map is the states of its lines beside the identity of its sort letter
satisfies the law whatever the controlled projectors (`physLegLaw_host`, from the interchange law `hostMap_legLaw`), so
its family commutes with the reader projectors (`physBlkF_host`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace Ribbon

section Generic

variable {N : ℕ} {W : Type} {Lp : ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ' : Fin T.letters → ι) {D : ℕ} (C : CodeFibre Φ D)
  (O : CodeOps F)
  (RQ : ∀ x : Fin T.letters, Mat F.dim (.letter (some (σ' x))) (.tensor codeLetter (.letter (some (σ' x)))))

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The law of the controlled projectors at two positions holds for the maps of the coupons at their atoms** when it
holds for the maps of the coupons. -/
theorem legLaw_couponAtomMap (P : Fin T.signature.coupons → Prop)
    (gR : ∀ c, P c → Mat F.dim (ofList (someL σ') (T.signature.input c)) (ofList (someL σ') (T.signature.output c)))
    (c : Fin T.signature.coupons) (r : TagRefs) {mi mo : ℕ}
    (hlaw : ∀ h : P c, (gR c h ⊗ₖ (1 : Mat F.dim codeLetter codeLetter)) * legAt O σ' RQ (T.signature.input c) mi =
      legAt O σ' RQ (T.signature.output c) mo * gR c h) :
    (couponAtomMap σ' P gR (Fin.castAdd T.letters c, r) ⊗ₖ (1 : Mat F.dim codeLetter codeLetter)) *
        legAt O σ' RQ ((withReaders T.signature).input (Fin.castAdd T.letters c)) mi =
      legAt O σ' RQ ((withReaders T.signature).output (Fin.castAdd T.letters c)) mo *
        couponAtomMap σ' P gR (Fin.castAdd T.letters c, r) := by
  classical
  by_cases hp : P c
  · rw [couponAtomMap_coupon σ' P gR c hp r]
    exact legLaw_listCast _ _ _ (hlaw hp)
  · have h0 : couponAtomMap σ' P gR (Fin.castAdd T.letters c, r) = 0 := by
      simp only [couponAtomMap, Fin.addCases_left, hp, ↓reduceDIte]
    rw [h0, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]

/-- **A plain role reading one sort port on each side commutes with the projectors of its sort ports at every pair of
outer labels** when its family at the atoms of its coupon is the fibre of the map of the coupon at the atoms, the
map of the coupon interchanges the controlled projectors at the positions of its sort ports, the projectors keep the
labels and their blocks on the sort letters, read through the letter columns, are the components of the controlled
projectors at the opened point of the tag, and the code maps are literal at the opened points. -/
theorem famComm_of_legLaw (hO : OpsLiteral C O) (h_rq : ∀ x, RQ x ∈ F.homSpan _ _)
    (Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
    (hPg : ∀ x t s s', Pg x t s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
    (pt : ℕ → Fin D)
    (hPC : ∀ x t a b, IsSortT ρ x → (letterCol Φ (someL σ') x a b)ᴴ * Pg x t * letterCol Φ (someL σ') x a b =
      codeCompOf C ⟨RQ x, h_rq x⟩ a b (pt t))
    (Ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (k : CompiledRole N W) (li lo : Layer N W) (hin : portReaders k.input = [li])
    (hout : portReaders (k.output ρ.words) = [lo])
    (hmi : li.pos < ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))).length)
    (hmo : lo.pos < ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length)
    (hsi : IsSortT ρ (((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))[li.pos]'hmi))
    (hso : IsSortT ρ (((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))[lo.pos]'hmo))
    (P : Fin T.signature.coupons → Prop)
    (gR : ∀ c, P c → Mat F.dim (ofList (someL σ') (T.signature.input c)) (ofList (someL σ') (T.signature.output c)))
    (hmem : ∀ refs : TagRefs, couponAtomMap σ' P gR (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ F.homSpan _ _)
    (hΨc : ∀ (refs : TagRefs) (a c : J₀),
      Ψ (Fin.castAdd T.letters (ρ.coupon k), refs) a c = Φ.map ⟨_, hmem refs⟩ a c)
    (hlaw : ∀ h : P (ρ.coupon k), (gR (ρ.coupon k) h ⊗ₖ (1 : Mat F.dim codeLetter codeLetter)) *
        legAt O σ' RQ (T.signature.input (ρ.coupon k)) li.pos =
      legAt O σ' RQ (T.signature.output (ρ.coupon k)) lo.pos * gR (ρ.coupon k) h) :
    FamComm ρ Φ (someL σ') Pg Ψ k := by
  intro inR tt a c
  have hBΨ := hΨc ((stdConfig ρ.words).refs k inR tt)
  set t := ((stdConfig ρ.words).refs k inR tt).1.2
  have hK := kronAt_conj_posOp_single Φ (someL σ') (fun x => Pg x t) (fun x s s' h => hPg x t s s' h)
  have hcong : ∀ (u : List (Fin T.letters)) (m : ℕ) (hm : m < u.length), IsSortT ρ u[m] →
      shapeAt Φ (someL σ')
          (fun x a b => (letterCol Φ (someL σ') x a b)ᴴ * Pg x t * letterCol Φ (someL σ') x a b) u m =
        shapeAt Φ (someL σ') (fun x a b => codeCompOf C ⟨RQ x, h_rq x⟩ a b (pt t)) u m :=
    fun u m hm hs => shapeAt_congr Φ _ _ _ u m hm (funext fun a' => funext fun b' => hPC _ t a' b' hs)
  rw [hin, hout, portProj_singleton, portProj_singleton]
  show _ * ((kronAt _ _ _ a c)ᴴ * posOp _ (PosFam.single li.pos fun x => Pg x t) * kronAt _ _ _ a c) =
    ((kronAt _ _ _ a c)ᴴ * posOp _ (PosFam.single lo.pos fun x => Pg x t) * kronAt _ _ _ a c) * _
  rw [hK, hK, hcong _ _ hmi hsi, hcong _ _ hmo hso, hBΨ a c]
  exact comm_of_legLaw C hO h_rq ⟨_, hmem ((stdConfig ρ.words).refs k inR tt)⟩ hmi hmo
    (legLaw_couponAtomMap σ' O RQ P gR (ρ.coupon k) ((stdConfig ρ.words).refs k inR tt) hlaw) (pt t) a c

end Generic

section Laws

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (F : Alphabet (PLetter Lf.period))

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (O : CodeOps F)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp)

variable (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) (Φ.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)

/-- **The law of a coupon with the controlled projectors at two positions**: at the correct parity its map, beside the
identity of the code, after the controlled projector at the position `mi` of its input word, is the controlled
projector at the position `mo` of its output word after its map, the code legs routed to the right end of the
words. -/
def PhysLegLaw (c : Fin (physTables T R).signature.coupons) (mi mo : ℕ) : Prop :=
  ∀ h : RoleParity (physRoleOf T R c),
    (gR c h ⊗ₖ (1 : Mat F.dim codeLetter codeLetter)) *
        legAt O (physLetterT T R) RQℓ ((physTables T R).signature.input c) mi =
      legAt O (physLetterT T R) RQℓ ((physTables T R).signature.output c) mo * gR c h

/-- **On a sort letter the blocks of the reader projector at a tag, read through the letter columns, are the components
of the controlled projector of the letter** at the opened point of the tag. -/
theorem letterCol_physPj {k : ℕ} (z : Fin k → Fin D) (x : Fin (physTables T R).letters) (t : ℕ)
    (hx : IsSortT (physRoles T R) x) (a b : J₀) :
    (letterCol Φ (someL (physLetterT T R)) x a b)ᴴ * physPj T R F Φ C RQℓ hRQℓ e z x t *
        letterCol Φ (someL (physLetterT T R)) x a b =
      codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ a b (e ((List.ofFn z).getD t 0)) := by
  ext i i'
  rw [letterCol_conj_apply, phys_h_pj T R F Φ C RQℓ hRQℓ e z x t hx,
    readerKron_eq_entry Φ (someL (physLetterT T R)) x _ a b _ _ (coordLabels_totEquiv Φ _ x a b i)]
  dsimp only [physQc]
  rw [codeCompOf_listCodeMap_fib (hRQℓ x).mem _ a b _, tagPointAt_one_fst, kronAt_listEndFib,
    letterCol_mul_conj_apply]

/-- **The families of the collected blocks commute with the reader projectors of their sort ports** at every pair of
outer labels, when the coupons of the blocks satisfy the law of the controlled projectors with the sort letter alone
on the input and after the lines on the output. -/
theorem phys_blk_f (hO : OpsLiteral C O)
    (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
    (hBlk : ∀ bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀,
      PhysLegLaw T R F O RQℓ gR ((physRoles T R).coupon (.block bw)) 0 ((physRoles T R).words bw).length)
    {k : ℕ} (z : Fin k → Fin D) (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    FamComm (physRoles T R) Φ (someL (physLetterT T R)) (physPj T R F Φ C RQℓ hRQℓ e z)
      (physFam T R F gR hgR Φ rdF (List.ofFn z)) (.block bw) := by
  have hu : (withReaders (physTables T R).signature).input
      (Fin.castAdd (physTables T R).letters ((physRoles T R).coupon (.block bw))) =
        [(physRoles T R).letter .even] := by
    rw [withReaders_input_coupon, (physRoles T R).input_eq]
    rfl
  have hv : (withReaders (physTables T R).signature).output
      (Fin.castAdd (physTables T R).letters ((physRoles T R).coupon (.block bw))) =
        ((physRoles T R).words bw).map (fun ℓ => (physRoles T R).letter (CompiledLetter.ofLine ℓ)) ++
          [(physRoles T R).letter .even] := by
    rw [withReaders_output_coupon, (physRoles T R).output_eq]
    show (((physRoles T R).words bw).map CompiledLetter.ofLine ++ [CompiledLetter.even]).map
      (physRoles T R).letter = _
    rw [List.map_append, List.map_map]
    rfl
  have hmi : (⟨0, .read .even⟩ : Layer Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)).pos <
      ((withReaders (physTables T R).signature).input
        (Fin.castAdd (physTables T R).letters ((physRoles T R).coupon (.block bw)))).length := by
    rw [hu]
    simp
  have hmo : (⟨((physRoles T R).words bw).length, .read .even⟩ :
        Layer Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)).pos <
      ((withReaders (physTables T R).signature).output
        (Fin.castAdd (physTables T R).letters ((physRoles T R).coupon (.block bw)))).length := by
    rw [hv]
    simp
  exact famComm_of_legLaw (physRoles T R) Φ (physLetterT T R) C O RQℓ hO (fun x => (hRQℓ x).mem)
    (physPj T R F Φ C RQℓ hRQℓ e z) (fun x t s s' h => phys_h_pl T R F Φ C RQℓ hRQℓ e z x t s s' h)
    (fun t => e ((List.ofFn z).getD t 0)) (fun x t a b hx => letterCol_physPj T R F Φ C RQℓ hRQℓ e z x t hx a b)
    (physFam T R F gR hgR Φ rdF (List.ofFn z)) (.block bw) ⟨0, .read .even⟩
    ⟨((physRoles T R).words bw).length, .read .even⟩ rfl (portReaders_block (physRoles T R) bw) hmi hmo
    (by rw [List.getElem_of_eq hu hmi]; exact isSortT_even (physRoles T R))
    (by
      rw [List.getElem_of_eq hv hmo]
      simp only [List.getElem_append_right (by simp : (List.map (fun ℓ => (physRoles T R).letter
        (CompiledLetter.ofLine ℓ)) ((physRoles T R).words bw)).length ≤ ((physRoles T R).words bw).length),
        List.length_map, Nat.sub_self]
      exact isSortT_even (physRoles T R))
    (fun c => RoleParity (physRoleOf T R c)) gR (fun refs => (phys_hg_c T R F gR hgR hzero _).mem)
    (fun refs a c => physFam_coupon T R F gR hgR Φ rdF hzero (List.ofFn z) _ refs a c) (hBlk bw)

/-- The input word of the coupon of a collected block is its sort letter. -/
theorem physBlock_input (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    [(physRoles T R).letter .even] = (physTables T R).signature.input ((physRoles T R).coupon (.block bw)) := by
  rw [(physRoles T R).input_eq]
  rfl

/-- The output word of the coupon of a collected block is its lines followed by its sort letter. -/
theorem physBlock_output (bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) :
    ((physRoles T R).words bw).map (fun ℓ => (physRoles T R).letter (CompiledLetter.ofLine ℓ)) ++
        [(physRoles T R).letter .even] =
      (physTables T R).signature.output ((physRoles T R).coupon (.block bw)) := by
  rw [(physRoles T R).output_eq]
  show _ = (((physRoles T R).words bw).map CompiledLetter.ofLine ++ [CompiledLetter.even]).map
    (physRoles T R).letter
  rw [List.map_append, List.map_map]
  rfl

end Laws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
