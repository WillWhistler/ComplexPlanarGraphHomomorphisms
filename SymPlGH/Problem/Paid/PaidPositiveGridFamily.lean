module

public import SymPlGH.Problem.Paid.PaidPositiveGridClosure

/-!
# Jointly paid positive grid closure points

Appending a fixed family of closure points composes the paid
queries through finite exact field extensions. Mapping an original
actual graph into any extension preserves its drawing and value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open PlanarHom.Complexity.MixedCode
open SymPlGH (polynomialClosure polynomialClosure_mono)
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Classical Matrix

variable {I : Type} [Fintype I] {n : ℕ}

private theorem embeddedGridCoordinates_mono
    (F G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K)
    (embed : ∀ x, G.intoQbar (φ x) = F.intoQbar x)
    (Y : Fin n → Matrix I I F.K) :
    ((fun x : I × I → F.K => fun p => F.complexEmbedding (x p)) '' gridActualBinaryCoordinates Y) ⊆
      ((fun x : I × I → G.K => fun p => G.complexEmbedding (x p)) ''
        gridActualBinaryCoordinates (fun i => (Y i).map φ)) := by
  rintro w ⟨_,⟨Z,rfl⟩,rfl⟩
  have graph : PlanarBinaryGraphValue (Set.range fun i => (Y i).map φ) (Z.val.map φ) := by
    apply PlanarBinaryGraphValue.map φ.toRingHom ?_ Z.property
    rintro _ ⟨i,rfl⟩
    exact ⟨(Y i).map φ,Set.mem_range_self i,1,by simp⟩
  refine ⟨fun p => (Z.val.map φ) p.1 p.2,⟨⟨Z.val.map φ,graph⟩,rfl⟩,?_⟩
  funext p
  change qbarComplexEmbedding (G.intoQbar (φ (Z.val p.1 p.2))) =
    qbarComplexEmbedding (F.intoQbar (Z.val p.1 p.2))
  rw [embed]

variable {Q W : Type} {q b u dt a : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

set_option backward.isDefEq.respectTransparency false in
/-- A finite family of positive grid closure tables is simultaneously
available on the prescribed shore in a single exact overfield. Every
original label and its policy survive in the paid language. -/
theorem exists_paidPositiveGridClosureFamily
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (labels : Fin n → Fin b) (tag : Fin dt) (placed : ∀ l, B (labels l) tag tag)
    (projection : D tag → I) (width : ℕ) (positiveWidth : 0 < width)
    (fibres : ∀ i, Nat.card {x : D tag // projection x = i} = width)
    (Y : Fin n → Matrix I I F.K)
    (read : ∀ l (x y : D tag), M (labels l) x.val y.val = Y l (projection x) (projection y))
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T qbits wbits oracle)
    (target : Fin a → I × I → Qbarˣ)
    (positive : ∀ j i, 0 < (qbarComplexEmbedding (target j i : Qbar)).re)
    (real : ∀ j i, ((qbarComplexEmbedding (target j i : Qbar)).re : ℂ) =
      qbarComplexEmbedding (target j i : Qbar))
    (member : ∀ j, (fun i => qbarComplexEmbedding (target j i : Qbar)) ∈
      polynomialClosure ((fun x : I × I → F.K => fun i => F.complexEmbedding (x i)) ''
        gridActualBinaryCoordinates Y)) :
    ∃ (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K)
      (c : ℕ) (M' : Fin c → Matrix (Fin q) (Fin q) G.K) (B' : Fin c → Fin dt → Fin dt → Prop)
      (keep : Fin b → Fin c) (newLabel : Fin a → Fin c),
      (∀ x, G.intoQbar (φ x) = F.intoQbar x) ∧
      (∀ l, M' (keep l) = (M l).map φ ∧ B' (keep l) = B l) ∧
      (∀ j, B' (newLabel j) tag tag) ∧
      (∀ j (x y : D tag), G.intoQbar (M' (newLabel j) x.val y.val) =
        (target j (projection x,projection y) : Qbar)) ∧
      Nonempty (DomainProductQuery G.planarHomBasis M' (fun l x => φ (U l x))
        (fun _ => 1) D B' T qbits wbits oracle) := by
  induction a with
  | zero =>
    exact ⟨F,AlgHom.id ℚ F.K,b,M,B,id,Fin.elim0,fun _ => rfl,fun _ => ⟨rfl,rfl⟩,
      fun j => j.elim0,fun j _ _ => j.elim0,⟨paid⟩⟩
  | succ a ih =>
    obtain ⟨G,φ,c,M₀,B₀,keep₀,new₀,fieldRead,keepRead,newPlaced,newRead,⟨access⟩⟩ :=
      ih (fun j => target j.castSucc) (fun j => positive j.castSucc)
        (fun j => real j.castSucc) (fun j => member j.castSucc)
    let labels₀ := keep₀ ∘ labels
    let Y₀ (j : Fin n) : Matrix I I G.K := (Y j).map φ
    have placed₀ (j : Fin n) : B₀ (labels₀ j) tag tag := by
      simpa only [labels₀,Function.comp_apply,(keepRead (labels j)).2] using placed j
    have read₀ (j : Fin n) (x y : D tag) : M₀ (labels₀ j) x.val y.val = Y₀ j (projection x) (projection y) := by
      simp only [labels₀,Function.comp_apply,(keepRead (labels j)).1,Y₀,Matrix.map_apply,read]
    have member₀ : (fun i => qbarComplexEmbedding (target (Fin.last a) i : Qbar)) ∈
        polynomialClosure ((fun x : I × I → G.K => fun i => G.complexEmbedding (x i)) ''
          gridActualBinaryCoordinates Y₀) :=
      polynomialClosure_mono (embeddedGridCoordinates_mono F G φ fieldRead Y) (member (Fin.last a))
    obtain ⟨E,ψ,d,M',B',keep₁,new₁,readField,readKeep,placedLast,readLast,⟨allPaid⟩⟩ :=
      exists_paidPositiveGridClosureLift G M₀ (fun l x => φ (U l x)) D B₀ T
        labels₀ tag placed₀ projection width positiveWidth fibres Y₀ read₀ access
        (target (Fin.last a)) (positive (Fin.last a)) (real (Fin.last a)) member₀
    let composed := ψ.comp φ
    let keep := keep₁ ∘ keep₀
    let newLabel : Fin (a+1) → Fin d := Fin.lastCases new₁ (keep₁ ∘ new₀)
    refine ⟨E,composed,d,M',B',keep,newLabel,fun x => (readField (φ x)).trans (fieldRead x),
      fun j => ?_,?_,?_,⟨allPaid⟩⟩
    · constructor
      · simp only [keep,Function.comp_apply,(readKeep (keep₀ j)).1,(keepRead j).1,composed,Matrix.map_map]
        rfl
      · simp only [keep,Function.comp_apply,(readKeep (keep₀ j)).2,(keepRead j).2]
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [newLabel,Fin.lastCases_last] using placedLast
      · simpa only [newLabel,Fin.lastCases_castSucc,Function.comp_apply,(readKeep (new₀ i)).2] using newPlaced i
    · intro j x y
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [newLabel,Fin.lastCases_last] using readLast x y
      · simp only [newLabel,Fin.lastCases_castSucc,Function.comp_apply,
          (readKeep (new₀ i)).1,Matrix.map_apply,readField,newRead]

end SymPlGH.TwoSorted
