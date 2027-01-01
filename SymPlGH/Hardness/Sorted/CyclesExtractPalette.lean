module

public import SymPlGH.Hardness.Sorted.FrameAccess

/-!
# The palette of the extraction queries

See Lemma 27.12. The queries of the extraction are plane codes
over one fixed palette over the exact field `F`: the equality `eq3` on the
rings, a seed tied edge on the chains, the Ising tied edge and the member
`Q` at the constraints, and the scalar `d` at isolated variables, with the
identity binary on the right. The equality and the tied edges are base
tensors. The member `Q` and the scalar are plane one-shore gadgets over
base tensors (`GenFree.realized`; the scalar is the trace of the identity
tied edge, `genFree_iso`). So base access gives access to the palette
(`exists_extractionPalette`, by `atomPaletteAccess_extend_realized`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Bridge SymPlGH.Hardness.Sorted.PumpOne
open scoped ComplexConjugate

variable {e d : ℕ} {G : Type}

/-- The nullary signature of value `d`. -/
def isoSig (K : Type) [Field K] (d : ℕ) : SymPlGH.Statement.Signature K d := ⟨0, fun _ => (d : K)⟩

/-- The identity binary. -/
def idSig (K : Type) [Field K] (d : ℕ) : SymPlGH.Statement.Signature K d :=
  ⟨2, fun a => if a 0 = a 1 then 1 else 0⟩

/-- The constant tensor `d`. -/
def isoT (d : ℕ) : Tensor e := fun _ => (d : ℂ)

/-- A Boolean character value squares to one. -/
theorem booleanCharacter_mul_self (c x : Cube e) :
    (SymPlGH.Core.booleanCharacter c x : ℂ) * SymPlGH.Core.booleanCharacter c x = 1 := by
  unfold SymPlGH.Core.booleanCharacter
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs <;> norm_num

/-- The identity tied edge has diagonal one. -/
theorem tiedEdge_half_diag (group : Fin e → G) (x : Cube e) :
    tiedEdge group (fun _ _ => (1 / 2 : ℂ)) x x = 1 := by
  simp only [tiedEdge, Matrix.of_apply, tiedWeight, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, booleanCharacter_mul_self, mul_one, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card (Cube e) : ℂ) = 2 ^ e := by
    simp [Fintype.card_bool]
  rw [hcard, div_pow, one_pow]
  field_simp

/-- Every subfield of `ℂ` contains `1/2`. -/
theorem half_mem (S : Subfield ℂ) : (1 / 2 : ℂ) ∈ S := by
  rw [one_div]
  exact S.inv_mem (by simp)

/-- **The scalar `d` is generated**: the trace of the identity tied edge. -/
theorem genFree_iso (group : Fin e → G) (S : Subfield ℂ) (pal : ℕ → Set (Tensor e))
    (cube : Fin d ≃ Cube e) : GenFree group S pal 0 (isoT d) := by
  have h2 := GenFree.tied (group := group) (S := S) (pal := pal) (fun _ _ => (1 / 2 : ℂ))
    (fun _ _ => half_mem S)
  have hc := GenFree.contract (m := 0) (k := 0) (h2.cast (by norm_num))
  refine (hc.cast (by norm_num)).congr fun l hl => ?_
  have hl0 : l = [] := List.eq_nil_of_length_eq_zero hl
  subst hl0
  simp only [List.take_nil, List.drop_nil, List.nil_append, ofBinary, List.getD_cons_zero,
    List.getD_cons_succ, tiedEdge_half_diag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, isoT]
  rw [← Fintype.card_congr cube, Fintype.card_fin]

/-- The labels of the extraction palette: the identity binary on the
right and, from the label `B` on, the equality, the seed and Ising tied
edges, the member `Q` and the scalar `d` on the left. -/
structure PaletteShape (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (P : SymPlGH.Statement.Palette F.K d) (B : ℕ) (group : Fin e → G)
    (wSeed wIsing : G → Bool → ℂ) (n : ℕ) (Q : Tensor e) : Prop where
  right : P.right = [idSig F.K d]
  eq : P.left[B]? = some (sigOf F cube 3 eq3)
  seed : P.left[B + 1]? = some (sigOf F cube 2 (ofBinary (tiedEdge group wSeed)))
  ising : P.left[B + 2]? = some (sigOf F cube 2 (ofBinary (tiedEdge group wIsing)))
  mem : P.left[B + 3]? = some (sigOf F cube n Q)
  iso : P.left[B + 4]? = some (isoSig F.K d)

/-- **The extraction palette.** From base access, a palette over `F` with
the identity binary on the right and, at five consecutive labels, the
equality, the seed and Ising tied edges, the member `Q` and the scalar `d`,
whose plane Holant problem reduces to the host. -/
theorem exists_extractionPalette {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (group : Fin e → G) (C : PlaneClass group) (pal : ℕ → Set (Tensor e))
    (generated : ∀ n f, f ∈ C.mem n ↔ GenMem group C.coeff pal n f)
    (F : ExactFieldPresentation) (exact : C.coeff = F.complexEmbedding.fieldRange)
    (cube : Fin d ≃ Cube e) (access : BaseAccess host group F pal cube)
    {n : ℕ} {Q : Tensor e} (hQ : Q ∈ C.mem n)
    (wSeed wIsing : G → Bool → ℂ) (hSeed : ∀ g t, wSeed g t ∈ C.coeff)
    (hIsing : ∀ g t, wIsing g t ∈ C.coeff) :
    ∃ (P : SymPlGH.Statement.Palette F.K d) (B : ℕ),
      AtomPaletteAccess host (exactPresentation F P) ∧
        PaletteShape F cube P B group wSeed wIsing n Q := by
  let ι := F.complexEmbedding
  have hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F := by
    intro z hz
    rw [coeffField, ← exact] at hz ⊢
    exact C.conj_mem z hz
  have hpal : ∀ {m : ℕ} {f : Tensor e}, f ∈ pal m → ∀ l : List (Cube e), l.length = m →
      f l ∈ coeffField F := by
    intro m f hf l hl
    rw [coeffField, ← exact]
    exact C.val ((generated _ _).mpr (GenMem.atom hf)) l hl
  have hS' : ∀ z ∈ coeffField F, z ∈ Set.range ι := fun z hz => RingHom.mem_fieldRange.mp hz
  have hQgen : GenFree group (coeffField F) pal n Q := by
    have hm := (generated n Q).mp hQ
    rw [exact] at hm
    exact GenMem.to_gen_free hS hm
  have hQval : ∀ l : List (Cube e), l.length = n → Q l ∈ coeffField F := by
    intro l hl
    rw [coeffField, ← exact]
    exact C.val hQ l hl
  obtain ⟨LQ, h_lq, h_rq⟩ := GenFree.realized (emb := ι) (cube := cube) hS' hQgen
  obtain ⟨LI, hLI, hRI⟩ := GenFree.realized (emb := ι) (cube := cube) hS'
    (genFree_iso group (coeffField F) pal cube)
  let base := LQ ++ LI
  have hbase : ∀ x ∈ base, BaseTensor group (coeffField F) pal x.1 x.2 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h_lq x hx
    · exact hLI x hx
  have bEq : BaseTensor group (coeffField F) pal 3 eq3 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have bTied : ∀ w : G → Bool → ℂ, (∀ g t, w g t ∈ C.coeff) →
      BaseTensor group (coeffField F) pal 2 (ofBinary (tiedEdge group w)) := by
    intro w hw
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, w, fun g t => ?_, rfl⟩)))
    rw [coeffField, ← exact]
    exact hw g t
  let eqSig := sigOf F cube 3 eq3
  let seedSig := sigOf F cube 2 (ofBinary (tiedEdge group wSeed))
  let isingSig := sigOf F cube 2 (ofBinary (tiedEdge group wIsing))
  let P₀ : SymPlGH.Statement.Palette F.K d :=
    ⟨base.map (fun x => sigOf F cube x.1 x.2) ++ [eqSig, seedSig, isingSig], [idSig F.K d]⟩
  have acc₀ : AtomPaletteAccess host (exactPresentation F P₀) := by
    refine access P₀ (fun σ hσ => ?_) (fun σ hσ => ?_)
    · rcases List.mem_append.mp hσ with hσ | hσ
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hσ
        exact ⟨x.2, hbase x hx, fun l hl =>
          signatureTensor_sigOf F cube x.1 x.2 (baseTensor_mem hS hpal (hbase x hx)) l hl⟩
      · have hmk : ∀ {m : ℕ} {f : Tensor e}, BaseTensor group (coeffField F) pal m f →
            ∃ g : Tensor e, BaseTensor group F.complexEmbedding.fieldRange pal (sigOf F cube m f).arity g ∧
              ∀ l : List (Cube e), l.length = (sigOf F cube m f).arity →
                g l = signatureTensor F.complexEmbedding cube (sigOf F cube m f) l :=
          fun {m f} hb => ⟨f, hb, fun l hl =>
            signatureTensor_sigOf F cube m f (baseTensor_mem hS hpal hb) l hl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
        rcases hσ with rfl | rfl | rfl
        · exact hmk bEq
        · exact hmk (bTied wSeed hSeed)
        · exact hmk (bTied wIsing hIsing)
    · rw [List.mem_singleton.mp hσ]
      exact ⟨rfl, fun x => rfl⟩
  have idR : IdentityRight P₀ := ⟨⟨0, by simp [paletteSide, P₀]⟩, rfl, fun a => rfl⟩
  have hleft : ∀ x ∈ base, LeftHas cube ι P₀ x.1 x.2 := by
    intro x hx
    exact leftHas_of_mem cube ι P₀ (σ := sigOf F cube x.1 x.2)
      (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
      (fun a => sigOf_table F cube x.1 x.2 (baseTensor_mem hS hpal (hbase x hx)) a)
  have hreal : ∀ σ ∈ [sigOf F cube n Q, isoSig F.K d], ∃ f : Tensor e,
      Realized cube ι P₀ σ.arity f ∧ ∀ a, ι (σ.table a) = toB cube σ.arity f a := by
    intro σ hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · exact ⟨Q, h_rq P₀ idR fun x hx => hleft x (List.mem_append_left _ hx),
        sigOf_table F cube n Q hQval⟩
    · refine ⟨isoT d, hRI P₀ idR fun x hx => hleft x (List.mem_append_right _ hx), fun a => ?_⟩
      simp [isoSig, isoT, toB, ι]
  have acc := atomPaletteAccess_extend_realized host (exactPresentation F P₀) ι cube
    [sigOf F cube n Q, isoSig F.K d] hreal acc₀
  refine ⟨P₀.extend [sigOf F cube n Q, isoSig F.K d] [], (base.map fun x => sigOf F cube x.1 x.2).length,
    acc, ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  simp [P₀, SymPlGH.Statement.Palette.extend, eqSig, seedSig, isingSig]

end SymPlGH.Hardness.Sorted.Cycles.Extract
