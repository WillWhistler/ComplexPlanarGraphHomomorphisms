module

public import SymPlGH.Hardness.Ordinary.PairRestrict
public import SymPlGH.Hardness.Ordinary.MomentAtomAccess
public import SymPlGH.Bridge.PlanarHomFieldAnswerRecode
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine

/-!
# Atom access of a cable from drawings of its lifted atoms

Lemma 37.2 (a cabled variable is an E-wire
with a free O-wire beside it, of alphabet E x O; it compiles into
Eul(H; Phi), every junction being even, and the restriction of a fixed finite
palette of this CSP whose members vanish off G to one class reduces to the
palette) and Section 37 (the four-root tensor, a cabled tensor of arity four
that vanishes unless its four arguments lie in one class).

A `CableSetting` is the data of a cable drawn with width two: binary labels on
a colour type `C` with undirected access to the host, the identity among them,
block ties of two block functions (the F-block on the base strand, the outer
class on the tag strand), and the pair of blocks of the cable, whose coloured
pairs `emb` are read by a cube label `κ` with fibres of equal size `w`.

A `LiftedAtom` of a tensor `f` of arity `n` on the cube is a signature on the
coloured pairs drawn with cables of width two (balanced, its drawing joining
its ports), vanishing unless its arguments share the blocks on both strands,
and equal to `w^{-n} f(κ ·)` on the coloured pairs of the cable. A
`LiftedIdentity` is the same for the identity binary on the right.

`atomAccess_of_lifted`: if every atom of a palette (atoms, conjugate mirrors,
`eq3` and the zero binary) has a lifted atom and the identity has a lifted
identity, the palette has atom access (`AtomAccess`), given the plane
statements for two roots. Every palette of atom readings is the restriction to
the cable of the palette of their lifted atoms, which is the pullback along
`κ` (`atomPaletteAccess_of_pairCableLift`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Statement SymPlGH.Cable SymPlGH.MixedRootedPair PlanarHom.Fisher
open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Boolean (Cube)
open SymPlGH.Complexity.Structured SymPlGH.Bridge
open scoped Classical

/-- **A cable drawn with width two** over binary labels with undirected access. -/
structure CableSetting {h : ℕ} (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation)
    (e : ℕ) where
  C : Type
  [fin : Fintype C]
  B₀ : Type
  B₁ : Type
  nb : ℕ
  M : Fin nb → Matrix C C F.K
  charge : Fin nb → ℤ
  access : BinaryPaletteAccessOn (UndirectedPlaneValid charge) host F M
  tie : Fin nb
  bt₀ : Fin nb
  bt₁ : Fin nb
  bridge : Fin nb
  blockOf₀ : C → B₀
  blockOf₁ : C → B₁
  tieId : M tie = 1
  hbt₀ : ∀ x y, M bt₀ x y = if blockOf₀ x = blockOf₀ y then 1 else 0
  hbt₁ : ∀ x y, M bt₁ x y = if blockOf₁ x = blockOf₁ y then 1 else 0
  bridgeRead : ∀ x y, M bridge x y = if x = y then 1 else 0
  zero₀ : charge bt₀ = 0
  zero₁ : charge bt₁ = 0
  bridgeZero : charge bridge = 0
  c₀ : C
  c₁ : C
  D : ℕ
  colour : Fin D ≃ (Fin 2 → C)
  d' : ℕ
  emb : Fin d' ≃ {x : Fin D // (fun y : B₀ × B₁ => y) ((fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1))) x) =
    (blockOf₀ c₀, blockOf₁ c₁)}
  κ : Fin d' → Cube e
  w : ℕ
  fib : ∀ z, Fintype.card {i // κ i = z} = w
  hw : (w : F.K) ≠ 0

attribute [instance] CableSetting.fin

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}

/-- **A lifted atom**: a signature on the coloured pairs of arity `n`, drawn
with cables of width two, vanishing off the blocks on both strands, and equal
to `w^{-n} f(κ ·)` on the coloured pairs of the cable. -/
structure LiftedAtom (S : CableSetting host F e) (n : ℕ) (f : Cycles.Tensor e) where
  table : (Fin n → Fin S.D) → F.K
  draw : CableDrawing 2 (RingHom.id F.K) S.M S.colour false ⟨n, table⟩
  conn : DrawingConn draw.graph
  bal : draw.Balanced S.charge (S.charge S.tie)
  local₀ : ∀ x : Fin n → Fin S.D, (∃ p p', S.blockOf₀ (S.colour (x p) 0) ≠ S.blockOf₀ (S.colour (x p') 0)) →
    table x = 0
  local₁ : ∀ x : Fin n → Fin S.D, (∃ p p', S.blockOf₁ (S.colour (x p) 1) ≠ S.blockOf₁ (S.colour (x p') 1)) →
    table x = 0
  restrict : ∀ y : Fin n → Fin S.d', F.complexEmbedding (table fun j => (S.emb (y j)).val) =
    ((S.w : ℂ)⁻¹) ^ n * f (List.ofFn fun j => S.κ (y j))

/-- **A lifted identity**: the identity binary on the right, lifted in the
same way. -/
structure LiftedIdentity (S : CableSetting host F e) where
  table : (Fin 2 → Fin S.D) → F.K
  draw : CableDrawing 2 (RingHom.id F.K) S.M S.colour true ⟨2, table⟩
  conn : DrawingConn draw.graph
  bal : draw.Balanced S.charge (S.charge S.tie)
  local₀ : ∀ x : Fin 2 → Fin S.D, (∃ p p', S.blockOf₀ (S.colour (x p) 0) ≠ S.blockOf₀ (S.colour (x p') 0)) →
    table x = 0
  local₁ : ∀ x : Fin 2 → Fin S.D, (∃ p p', S.blockOf₁ (S.colour (x p) 1) ≠ S.blockOf₁ (S.colour (x p') 1)) →
    table x = 0
  restrict : ∀ y : Fin 2 → Fin S.d', table (fun j => (S.emb (y j)).val) = if S.κ (y 0) = S.κ (y 1) then 1 else 0

/-- A cable drawing transported along an equality of signatures. -/
def castCable {A K C : Type} [CommSemiring A] [CommSemiring K] [Fintype C] {d b w : ℕ} {ι : A →+* K}
    {M : Fin b → Matrix C C K} {colour : Fin d ≃ (Fin w → C)} {side : Bool} {σ τ : SymPlGH.Statement.Signature A d} (hστ : σ = τ)
    (D : CableDrawing w ι M colour side σ) : CableDrawing w ι M colour side τ := hστ ▸ D

/-- Casting a cable drawing keeps it connected. -/
theorem castCable_conn {A K C : Type} [CommSemiring A] [CommSemiring K] [Fintype C] {d b w : ℕ} {ι : A →+* K}
    {M : Fin b → Matrix C C K} {colour : Fin d ≃ (Fin w → C)} {side : Bool} {σ τ : SymPlGH.Statement.Signature A d} (hστ : σ = τ)
    (D : CableDrawing w ι M colour side σ) (hD : DrawingConn D.graph) : DrawingConn (castCable hστ D).graph := by
  subst hστ; exact hD

/-- Casting a cable drawing keeps it balanced. -/
theorem castCable_balanced {A K C : Type} [CommSemiring A] [CommSemiring K] [Fintype C] {d b w : ℕ}
    {ι : A →+* K} {M : Fin b → Matrix C C K} {colour : Fin d ≃ (Fin w → C)} {side : Bool} {σ τ : SymPlGH.Statement.Signature A d}
    (hστ : σ = τ) (D : CableDrawing w ι M colour side σ) (charge : Fin b → ℤ) (t : ℤ) (hD : D.Balanced charge t) :
    (castCable hστ D).Balanced charge t := by
  subst hστ; exact hD

/-- **Atom access from lifted atoms** (Lemmas 37.3 and 37.5): if every atom
reading of `pal` has a lifted atom and the identity a lifted identity, every
palette of atom readings with identities on the right has access, given the
plane statements for two roots. -/
theorem atomAccess_of_lifted (cable : PairCableCofacial) (glue : PairGlueCofacial)
    (S : CableSetting host F e) (pal : ℕ → Set (Cycles.Tensor e))
    (atoms : ∀ {n : ℕ} {f : Cycles.Tensor e}, AtomTensor pal n f → LiftedAtom S n f)
    (ident : LiftedIdentity S) {d : ℕ} (cube : Fin d ≃ Cube e) :
    AtomAccess host F pal cube := by
  intro pal' hleft hright
  have hl : ∀ i : Fin pal'.left.length, ∃ f : Cycles.Tensor e,
      AtomTensor pal (pal'.left.get i).arity f ∧
        ∀ l : List (Cube e), l.length = (pal'.left.get i).arity →
          f l = signatureTensor F.complexEmbedding cube (pal'.left.get i) l :=
    fun i => hleft _ (List.get_mem _ _)
  choose f hf hfv using hl
  let lift (i : Fin pal'.left.length) : LiftedAtom S (pal'.left.get i).arity (f i) := atoms (hf i)
  let Lpal : Palette F.K S.D :=
    ⟨List.ofFn fun i => ⟨(pal'.left.get i).arity, (lift i).table⟩,
      pal'.right.map fun _ => ⟨2, ident.table⟩⟩
  let L : SymPlGH.Statement.Presentation S.D := exactPresentation F Lpal
  have getL : ∀ i : Fin L.palette.left.length,
      L.palette.left.get i = ⟨(pal'.left.get (Fin.cast List.length_ofFn i)).arity,
        (lift (Fin.cast List.length_ofFn i)).table⟩ :=
    fun i => List.get_ofFn _ i
  have lenR : L.palette.right.length = pal'.right.length := List.length_map _
  have mem_r : ∀ σ ∈ L.palette.right, σ = ⟨2, ident.table⟩ := by
    intro σ hσ
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hσ
    rfl
  have getR : ∀ i : Fin L.palette.right.length, L.palette.right.get i = ⟨2, ident.table⟩ :=
    fun i => mem_r _ (List.get_mem _ _)
  let drawLeft : ∀ i : Fin L.palette.left.length, CableDrawing 2 (RingHom.id F.K) S.M S.colour false
      (L.palette.left.get i) := fun i => castCable (getL i).symm (lift _).draw
  let drawRight : ∀ i : Fin L.palette.right.length, CableDrawing 2 (RingHom.id F.K) S.M S.colour true
      (L.palette.right.get i) := fun i => castCable (getR i).symm ident.draw
  have memL : ∀ σ ∈ L.palette.left, ∃ i : Fin pal'.left.length, σ = ⟨(pal'.left.get i).arity, (lift i).table⟩ := by
    intro σ hσ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hσ
    exact ⟨i, rfl⟩
  have local₀ : ∀ σ ∈ L.palette.left ++ L.palette.right, ∀ x : Fin σ.arity → Fin S.D,
      (∃ p p', S.blockOf₀ (S.colour (x p) 0) ≠ S.blockOf₀ (S.colour (x p') 0)) → σ.table x = 0 := by
    intro σ hσ x hx
    rcases List.mem_append.mp hσ with hσ | hσ
    · obtain ⟨i, rfl⟩ := memL σ hσ
      exact (lift i).local₀ x hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hσ
      exact ident.local₀ x hx
  have local₁ : ∀ σ ∈ L.palette.left ++ L.palette.right, ∀ x : Fin σ.arity → Fin S.D,
      (∃ p p', S.blockOf₁ (S.colour (x p) 1) ≠ S.blockOf₁ (S.colour (x p') 1)) → σ.table x = 0 := by
    intro σ hσ x hx
    rcases List.mem_append.mp hσ with hσ | hσ
    · obtain ⟨i, rfl⟩ := memL σ hσ
      exact (lift i).local₁ x hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hσ
      exact ident.local₁ x hx
  let κ'' : Fin S.d' → Fin d := fun y => cube.symm (S.κ y)
  have fib : ∀ j, Fintype.card {i // κ'' i = j} = S.w := by
    intro j
    rw [← S.fib (cube j)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp [κ'', Equiv.symm_apply_eq])
  have hL : ∀ i : Fin pal'.left.length,
      restrictDomainSignature (fun y => (S.emb y).val) ⟨(pal'.left.get i).arity, (lift i).table⟩ =
        Quotient.pullbackSignature κ'' ((S.w : F.K))⁻¹ (pal'.left.get i) := by
    intro i
    simp only [restrictDomainSignature, Quotient.pullbackSignature]
    congr 1
    funext y
    apply F.complexEmbedding.injective
    simp only [Function.comp_def]
    rw [(lift i).restrict y, map_mul, map_pow, map_inv₀, map_natCast]
    congr 1
    have hlen : (List.ofFn fun j => S.κ (y j)).length = (pal'.left.get i).arity := by simp
    rw [hfv i _ hlen]
    unfold signatureTensor
    rw [dite_eq_left_of_eq_true (eq_true hlen)]
    congr 2
    funext j
    simp [κ'']
  have hR : ∀ σ ∈ pal'.right, restrictDomainSignature (fun y => (S.emb y).val) ⟨2, ident.table⟩ =
      Quotient.pullbackSignature κ'' 1 σ := by
    intro σ hσ
    obtain ⟨h2, hid⟩ := hright σ hσ
    obtain ⟨n, t⟩ := σ
    dsimp only at h2 hid
    subst h2
    simp only [restrictDomainSignature, Quotient.pullbackSignature]
    congr 1
    funext y
    simp only [Function.comp_def]
    rw [ident.restrict y, one_pow, one_mul, hid]
    simp [κ'']
  have hmatch : restrictPresentation L (fun y : S.B₀ × S.B₁ => y)
      (fun x => (S.blockOf₀ (S.colour x 0), S.blockOf₁ (S.colour x 1))) (S.blockOf₀ S.c₀, S.blockOf₁ S.c₁) S.emb =
        Quotient.pullbackPresentation (exactPresentation F pal') κ'' S.w := by
    simp only [restrictPresentation, Quotient.pullbackPresentation, restrictDomainPalette, Quotient.pullbackPalette,
      L, Lpal, exactPresentation]
    congr 2
    · rw [List.map_ofFn]
      conv_rhs => rw [← List.ofFn_get pal'.left, List.map_ofFn]
      congr 1
      funext i
      exact hL i
    · rw [List.map_map]
      exact List.map_congr_left fun σ hσ => hR σ hσ
  let recode : Program F.K L.K (PlanarHom.Complexity.numberFieldEncoding F.planarHomBasis).toFinEncoding
      (valueBitEncoding L) :=
    (Program.ofPolytime L.bitEncoding (valueBitEncoding L) id (coordinates_to_bitized_value_polytime L)).comp
      (Program.ofPolytime (PlanarHom.Complexity.numberFieldEncoding F.planarHomBasis).toFinEncoding
        L.bitEncoding (LinearMap.id : F.K →ₗ[ℚ] F.K)
        (PlanarHomFieldAnswerRecode.source_to_presentation_bits F.planarHomBasis L (LinearMap.id : F.K →ₗ[ℚ] F.K)))
  have hrecode : ∀ x, recode.run x = x := fun x => by
    simp only [recode, Program.comp_run, Program.ofPolytime_run]
    rfl
  exact atomPaletteAccess_of_pairCableLift host L (exactPresentation F pal') F S.M S.charge (RingHom.id F.K)
    S.colour S.blockOf₀ S.blockOf₁ drawLeft drawRight S.tie S.bt₀ S.bt₁ S.bridge S.tieId S.hbt₀ S.hbt₁
    S.bridgeRead S.zero₀ S.zero₁ S.bridgeZero local₀ local₁
    (fun i => castCable_conn _ _ (lift _).conn) (fun i => castCable_conn _ _ ident.conn)
    (fun i => castCable_balanced _ _ _ _ (lift _).bal) (fun i => castCable_balanced _ _ _ _ ident.bal)
    cable glue S.access recode hrecode S.c₀ S.c₁ S.emb κ'' S.w fib (by exact_mod_cast S.hw)
    hmatch

end SymPlGH.Hardness.Ordinary.Moments
