module

public import SymPlGH.Decision.Even.Exist.SiteKinds
public import SymPlGH.Decision.Even.CertTestLink

/-!
# The replica test on the native maps of the mark leg

Section 42 (the test of the output space at the neutral left pair), Theorem 42.2 (consequently `T̄_LL` lies in
the native span at the neutral left pair and passes the linear test) and Lemma 41.2 (the mixed replica test: four
digits with the exponents `(1,1,1,3)`, the head tuple `(x, x, x, y)` and the tail tuple `(y, y, y, x)`).

The colours of the site of a mixed replica over `q₀` colours are the four-tuples of `q₀` colours
(`replicaColour`). The replica test on the native maps of the mark leg (`ReplicaHeadTail`) states that every native
endomorphism of the site of the left shore, and every native effect on two such sites, takes equal values at the
head tuples and at the tail tuples. Read in the flat coordinates of the native class of an even certificate whose
kinds are the sites, these are the two head–tail clauses of the interval laws (`RemData.headTail_of_replica`,
`RemData.headTail₂_of_replica`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Replica
open scoped Matrix Kronecker BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}

/-- **The colour of the site of a mixed replica** over `q₀` colours at a four-tuple of colours: its flat index. -/
def replicaColour {q₀ : ℕ} (hq : q₀ ^ 4 = q) (t : Fin 4 → Fin q₀) : Fin q :=
  Fin.cast hq (finFunctionFinEquiv t)

variable (DL : NativeBankShoreData L)

/-- **The replica test on the native maps of the mark leg** (Theorems 41.3 and 42.2): every native
endomorphism of the site of the left shore, and every native effect on two such sites, takes equal values at the
head tuples `(x, x, x, y)` and at the tail tuples `(y, y, y, x)` of the mixed replica over `q₀` colours. -/
def ReplicaHeadTail (q₀ : ℕ) (hq : q₀ ^ 4 = q) : Prop :=
  (∀ f ∈ (siteObj DL.control).Hom (siteObj DL.control), ∀ a b c e : Fin q₀,
    f (replicaColour hq (replicaHead 3 b e)) (replicaColour hq (replicaHead 3 a c)) =
      f (replicaColour hq (replicaTail 3 b e)) (replicaColour hq (replicaTail 3 a c))) ∧
  (∀ g ∈ ((siteObj DL.control).tensor (siteObj DL.control)).Hom (unitObj D.residuePalette), ∀ a b c e : Fin q₀,
    g () (replicaColour hq (replicaHead 3 a c), replicaColour hq (replicaHead 3 b e)) =
      g () (replicaColour hq (replicaTail 3 a c), replicaColour hq (replicaTail 3 b e)))

variable {DL} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {E : EvenTableLetters D DL DR C}

namespace RemData

variable (Q : RemData E) (Mi : MirrorData D.residuePalette) {q₀ : ℕ} {hq : q₀ ^ 4 = q}

/-- The flat index of a replica colour on the mark kind is the index of the colour tuple. -/
theorem wordEqv_replica (t : Fin 4 → Fin q₀) :
    (((Q.family (siteKinds DL DR)).wordEqv [.kind 0] (replicaColour hq t, ()) : Fin _) : ℕ) =
      (finFunctionFinEquiv t : ℕ) := by
  rw [LetterFamily.wordEqv_one]
  rfl

/-- The flat index of a pair of replica colours is the first tuple index times `q` plus the second. -/
theorem wordEqv_replica₂ (t t' : Fin 4 → Fin q₀) :
    (((Q.family (siteKinds DL DR)).wordEqv [.kind 0, .kind 0] (replicaColour hq t, (replicaColour hq t', ())) :
      Fin _) : ℕ) = (finFunctionFinEquiv t : ℕ) * q + (finFunctionFinEquiv t' : ℕ) := by
  rw [LetterFamily.wordEqv_two]
  rfl

/-- **The native maps of the mark leg pass the replica test** in the flat coordinates of the native class: the
head–tail clause of the interval laws. -/
theorem headTail_of_replica (h : ReplicaHeadTail DL q₀ hq) :
    ∀ F ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind 0] [.kind 0], ∀ a < q₀, ∀ b < q₀, ∀ c < q₀, ∀ e < q₀,
      F (Cert.headIdx q₀ b e) (Cert.headIdx q₀ a c) = F (Cert.tailIdx q₀ b e) (Cert.tailIdx q₀ a c) := by
  intro F hF a ha b hb c hc e he
  obtain ⟨f, hf, rfl⟩ : ∃ f : Matrix ((siteObj DL.control).tensor (unitObj D.residuePalette)).X
      ((siteObj DL.control).tensor (unitObj D.residuePalette)).X ℂ,
      f ∈ ((siteObj DL.control).tensor (unitObj D.residuePalette)).Hom
        ((siteObj DL.control).tensor (unitObj D.residuePalette)) ∧
      (Q.family (siteKinds DL DR)).flat [.kind 0] [.kind 0] f = F := hF
  have hf' : (runit (siteObj DL.control))ᴴ * (f * runit (siteObj DL.control)) ∈
      (siteObj DL.control).Hom (siteObj DL.control) :=
    comp_mem (comp_mem (runit_mem _) hf) (adjoint_mem Mi (runit_mem _))
  have key := h.1 _ hf' ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩
  have ev : ∀ p p' : Fin q, ((runit (siteObj DL.control))ᴴ * (f * runit (siteObj DL.control))) p p' =
      f (p, ()) (p', ()) := by
    intro p p'
    simp [Matrix.mul_apply, runit, Matrix.one_apply, Fintype.sum_prod_type]
  rw [ev, ev] at key
  have e1 := (Q.family (siteKinds DL DR)).flat_apply (X := [.kind 0]) (Y := [.kind 0]) f
    (replicaColour hq (replicaHead 3 ⟨b, hb⟩ ⟨e, he⟩), ()) (replicaColour hq (replicaHead 3 ⟨a, ha⟩ ⟨c, hc⟩), ())
  have e2 := (Q.family (siteKinds DL DR)).flat_apply (X := [.kind 0]) (Y := [.kind 0]) f
    (replicaColour hq (replicaTail 3 ⟨b, hb⟩ ⟨e, he⟩), ()) (replicaColour hq (replicaTail 3 ⟨a, ha⟩ ⟨c, hc⟩), ())
  rw [Q.wordEqv_replica, Q.wordEqv_replica, Cert.finFun_head, Cert.finFun_head] at e1
  rw [Q.wordEqv_replica, Q.wordEqv_replica, Cert.finFun_tail, Cert.finFun_tail] at e2
  simp only at e1 e2
  show (Q.family (siteKinds DL DR)).flat [.kind 0] [.kind 0] f _ _ =
    (Q.family (siteKinds DL DR)).flat [.kind 0] [.kind 0] f _ _
  rw [e1, e2]
  exact key

/-- **The native effects on two mark legs pass the replica test** in the flat coordinates of the native class: the
second head–tail clause of the interval laws. -/
theorem headTail₂_of_replica (h : ReplicaHeadTail DL q₀ hq) :
    ∀ G ∈ ((Q.family (siteKinds DL DR)).nc Mi).N [.kind 0, .kind 0] [], ∀ a < q₀, ∀ b < q₀, ∀ c < q₀, ∀ e < q₀,
      G 0 (Cert.headIdx q₀ a c * q + Cert.headIdx q₀ b e) =
        G 0 (Cert.tailIdx q₀ a c * q + Cert.tailIdx q₀ b e) := by
  intro G hG a ha b hb c hc e he
  obtain ⟨g, hg, rfl⟩ : ∃ g : Matrix (unitObj D.residuePalette).X
      ((siteObj DL.control).tensor ((siteObj DL.control).tensor (unitObj D.residuePalette))).X ℂ,
      g ∈ ((siteObj DL.control).tensor ((siteObj DL.control).tensor (unitObj D.residuePalette))).Hom
        (unitObj D.residuePalette) ∧
      (Q.family (siteKinds DL DR)).flat [.kind 0, .kind 0] [] g = G := hG
  have hg' : g * ((1 : Matrix (siteObj DL.control).X (siteObj DL.control).X ℂ) ⊗ₖ runit (siteObj DL.control)) ∈
      ((siteObj DL.control).tensor (siteObj DL.control)).Hom (unitObj D.residuePalette) :=
    comp_mem (tensor_mem (NativeObject.one_mem _) (runit_mem _)) hg
  have key := h.2 _ hg' ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩
  have ev : ∀ p p' : Fin q,
      (g * ((1 : Matrix (siteObj DL.control).X (siteObj DL.control).X ℂ) ⊗ₖ runit (siteObj DL.control))) () (p, p') =
        g () (p, (p', ())) := by
    intro p p'
    simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, runit, Fintype.sum_prod_type]
  rw [ev, ev] at key
  have w0 : (((Q.family (siteKinds DL DR)).wordEqv [] () : Fin _) : ℕ) = 0 := LetterFamily.wordEqv_nil _ _
  have e1 := (Q.family (siteKinds DL DR)).flat_apply (X := [.kind 0, .kind 0]) (Y := []) g ()
    (replicaColour hq (replicaHead 3 ⟨a, ha⟩ ⟨c, hc⟩), (replicaColour hq (replicaHead 3 ⟨b, hb⟩ ⟨e, he⟩), ()))
  have e2 := (Q.family (siteKinds DL DR)).flat_apply (X := [.kind 0, .kind 0]) (Y := []) g ()
    (replicaColour hq (replicaTail 3 ⟨a, ha⟩ ⟨c, hc⟩), (replicaColour hq (replicaTail 3 ⟨b, hb⟩ ⟨e, he⟩), ()))
  rw [w0, Q.wordEqv_replica₂, Cert.finFun_head, Cert.finFun_head] at e1
  rw [w0, Q.wordEqv_replica₂, Cert.finFun_tail, Cert.finFun_tail] at e2
  simp only at e1 e2
  show (Q.family (siteKinds DL DR)).flat [.kind 0, .kind 0] [] g _ _ =
    (Q.family (siteKinds DL DR)).flat [.kind 0, .kind 0] [] g _ _
  rw [e1, e2]
  exact key

end RemData

end SymPlGH.Decision.Even.Exist
