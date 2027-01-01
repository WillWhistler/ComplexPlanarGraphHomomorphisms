module

public import SymPlGH.Even.Direct.White.WhitePetalFuseFactors

/-!
# Combining the vacua of a list into the two factors of the normal form

Section 14: the list `Σ` is sorted stably by shore, a current moving past a current of the other shore by
transport (Section 14), adjacent currents of one shore are combined by the coisometries `R` of Section 14, and the
recorded sorting is reversed with the adjoints `R^*`. For a list of factors, each with its shore, `vnormE` is a map
from the
two factors `B`, `A` of the normal form to the words of the list that feeds `ω_B ⊗ ω_A` to a multiple of the juxtaposed
vacua of the list (`ReplayTable.FoldedExtraction.feeds_vnormE`), natural for both strands
(`ReplayTable.FoldedExtraction.ndn_vnormE`). It is built by prepending the factors one at a time
(`vprependE`): a factor of the shore of `B` is joined to `B` by the adjoint product (`vjoinE`); a factor of the other
shore first crosses `B` by the inverse transport through the one-letter word of its current, then is joined to `A`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Assoc

variable {K : Type} [CommRing K] {dim : ℕ → ℕ}

/-- **Reassociating a state juxtaposed from three parts.** -/
theorem tensorState_assoc {A B C : Word} (f g h : List ℕ → K) (y : List ℕ) (vy : Valid dim ((A ++ B) ++ C) y) :
    f ((y.take (A ++ B).length).take A.length) * g ((y.take (A ++ B).length).drop A.length) *
        h (y.drop (A ++ B).length) =
      f (y.take A.length) * (g ((y.drop A.length).take B.length) * h ((y.drop A.length).drop B.length)) := by
  have ly := fuseValid_length vy
  simp only [List.length_append] at ly ⊢
  have e1 : (y.take (A.length + B.length)).take A.length = y.take A.length := by
    rw [List.take_take,min_eq_left (by omega)]
  have e2 : (y.take (A.length + B.length)).drop A.length = (y.drop A.length).take B.length := by
    rw [List.drop_take,Nat.add_sub_cancel_left]
  have e3 : y.drop (A.length + B.length) = (y.drop A.length).drop B.length := by
    rw [List.drop_drop]
  rw [e1,e2,e3]
  ring

end Assoc

section NFeeds

variable {K : Type} [CommRing K] {A : Alphabet K} {ws : WordProgram} {ps : List (ℕ × Blocks K)}

/-- **A natural recipe feeding vacua**: it denotes a map natural for the listed passages that feeds `v'` to `c · v`. -/
def Expr.NFeeds (A : Alphabet K) (ws : WordProgram) (ps : List (ℕ × Blocks K)) (e : Expr) (W' W : Word)
    (v' v : List ℕ → K) (c : K) : Prop :=
  ∃ G, e.NDen A ws ps W' W G ∧ FeedsVacua A.dim W' W G v' v c

/-- Feeding vacua composes along a composition, with the product of the scales. -/
theorem Expr.NFeeds.comp {f g : Expr} {W₀ W₁ W₂ : Word} {v₀ v₁ v₂ : List ℕ → K} {c₁ c₂ : K}
    (hf : f.NFeeds A ws ps W₀ W₁ v₀ v₁ c₁) (hg : g.NFeeds A ws ps W₁ W₂ v₁ v₂ c₂) :
    (Expr.comp f g).NFeeds A ws ps W₀ W₂ v₀ v₂ (c₁ * c₂) := by
  obtain ⟨F,nF,fF⟩ := hf
  obtain ⟨G,nG,fG⟩ := hg
  exact ⟨_,Expr.ndn_comp nF nG,fF.comp fG⟩

/-- Feeding vacua is additive over a tensor, with the product of the scales. -/
theorem Expr.NFeeds.tensor {f g : Expr} {W₁' W₁ W₂' W₂ : Word} {v₁' v₁ v₂' v₂ : List ℕ → K} {c₁ c₂ : K}
    (hf : f.NFeeds A ws ps W₁' W₁ v₁' v₁ c₁) (hg : g.NFeeds A ws ps W₂' W₂ v₂' v₂ c₂) :
    (Expr.tensor f g).NFeeds A ws ps (W₁' ++ W₂') (W₁ ++ W₂)
      (fun x => v₁' (x.take W₁'.length) * v₂' (x.drop W₁'.length))
      (fun x => v₁ (x.take W₁.length) * v₂ (x.drop W₁.length)) (c₁ * c₂) := by
  obtain ⟨F,nF,fF⟩ := hf
  obtain ⟨G,nG,fG⟩ := hg
  exact ⟨_,Expr.ndn_tensor nF nG,fF.tensor fG⟩

/-- Feeding vacua depends only on the values at valid indices. -/
theorem Expr.NFeeds.congr {e : Expr} {W' W : Word} {v' v w' w : List ℕ → K} {c c' : K}
    (h : e.NFeeds A ws ps W' W v' v c) (sv' : ∀ i, Valid A.dim W' i → v' i = w' i)
    (sv : ∀ o, Valid A.dim W o → v o = w o) (sc : c = c') : e.NFeeds A ws ps W' W w' w c' := by
  obtain ⟨G,nG,fG⟩ := h
  exact ⟨G,nG,fG.congr (fun _ _ _ _ => rfl) sv' sv sc⟩

/-- Feeding vacua can be transported along equal words. -/
theorem Expr.NFeeds.cast {e : Expr} {W' W W₁' W₁ : Word} {v' v : List ℕ → K} {c : K}
    (h : e.NFeeds A ws ps W' W v' v c) (e' : W' = W₁') (e₁ : W = W₁) : e.NFeeds A ws ps W₁' W₁ v' v c := by
  subst e' e₁
  exact h

end NFeeds

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- The word of a list of factors. -/
def vlistW (fs : List (Option ℕ)) : Word := fs.flatMap X.vacW

/-- The juxtaposed states of a list of factors. -/
def vlistS : List (Option ℕ) → List ℕ → K
  | [] => fun x => if x = [] then 1 else 0
  | o :: fs => fun x => X.vacS o (x.take (X.vacW o).length) * vlistS fs (x.drop (X.vacW o).length)

/-- The vacuum word of a cons list is the vacuum word of the head followed by the rest. -/
theorem vlistW_cons (o : Option ℕ) (fs : List (Option ℕ)) : X.vlistW (o :: fs) = X.vacW o ++ X.vlistW fs := by
  simp [vlistW]

/-- The factor after a vacuum `ω` joins the factor `o` of its shore on its right: the product current of the two. -/
def vjoinF (ω : ℕ) : Option ℕ → Option ℕ
  | none => some ω
  | some ω₂ => some (X.vacuumOf (X.productLetter (X.vacLetter ω₂) (X.vacLetter ω)))

/-- The scale of the join. -/
def vjoinScale (ω : ℕ) : Option ℕ → K
  | none => 1
  | some ω₂ => (X.productAdjointScale (X.vacLetter ω₂) (X.vacLetter ω) : K)

/-- **The splitting of the joined factor** into `ω` and `o`: the identity for an empty `o`, else the adjoint
product. -/
def vjoinE (F : FuseAddrs) (ω : ℕ) : Option ℕ → Expr
  | none => X.idOpt F (some ω)
  | some ω₂ => currentSplitE F.e₀ (F.letter (X.productLetter (X.vacLetter ω₂) (X.vacLetter ω)) true)
      (F.letter (X.productLetter (X.vacLetter ω₂) (X.vacLetter ω)) false)
      (F.prodWord (X.vacLetter ω) (X.vacLetter ω₂)) (F.letter (X.vacLetter ω) true) (F.letter (X.vacLetter ω₂) true)
      (X.productAdjoint (X.vacLetter ω₂) (X.vacLetter ω))

/-- The entries of the splitting of the joined factor. -/
def vjoinG (ω : ℕ) : Option ℕ → List ℕ → List ℕ → K
  | none => fun o i => if o = i then 1 else 0
  | some ω₂ => fun o i => T.alphabet.coupon (X.productAdjoint (X.vacLetter ω₂) (X.vacLetter ω)) ([] : Word)
      ([(X.productLetter (X.vacLetter ω₂) (X.vacLetter ω),false),(X.vacLetter ω,true),(X.vacLetter ω₂,true)] : Word)
      (i.reverse ++ o) []

variable {F : FuseAddrs} {ws : WordProgram} {cross : List ℕ}

/-- Joining a vacuum keeps a factor correct. -/
theorem factorOK_vjoinF {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) {o : Option ℕ} (h : T.FactorOK s o) :
    T.FactorOK s (X.vjoinF ω o) := by
  intro ω' e
  cases o with
  | none => simp only [vjoinF,Option.some.injEq] at e; exact e ▸ hω
  | some ω₂ =>
    simp only [vjoinF,Option.some.injEq] at e
    subst e
    exact (X.productMem s ω₂ (h ω₂ rfl) ω hω).1

/-- **The splitting of the joined factor is natural.** -/
theorem ndn_vjoinE (fits : T.FuseFits X F ws cross) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) {o : Option ℕ}
    (h : T.FactorOK s o) :
    (X.vjoinE F ω o).NDen T.alphabet ws T.strandPasses (X.vacW (X.vjoinF ω o)) (X.vacW (some ω) ++ X.vacW o)
      (X.vjoinG ω o) := by
  cases o with
  | none =>
    exact (X.ndn_idOpt fits (ps := T.strandPasses) (s := s) (fun _ e => (Option.some.inj e) ▸ hω)).cast rfl
      (by simp [vacW])
  | some ω₂ =>
    have h₂ := h ω₂ rfl
    obtain ⟨hC,lC⟩ := X.productMem s ω₂ h₂ ω hω
    have hc := fits.letter s _ hC true
    have hs := fits.letter s _ hC false
    rw [lC] at hc hs
    have N := T.ndn_currentSplitE hω h₂ fits.empty hc hs (fits.prodWord s ω hω ω₂ h₂) (fits.letter s ω hω true)
      (fits.letter s ω₂ h₂ true)
    refine N.cast ?_ (by simp [vacW])
    simp only [vjoinF,vacW,lC]

/-- **The splitting of the joined factor feeds its vacuum** to a multiple of the two vacua. -/
theorem feeds_vjoinE {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) {o : Option ℕ} (h : T.FactorOK s o) :
    FeedsVacua T.alphabet.dim (X.vacW (X.vjoinF ω o)) (X.vacW (some ω) ++ X.vacW o) (X.vjoinG ω o)
      (X.vacS (X.vjoinF ω o)) (X.vlistS [some ω,o]) (X.vjoinScale ω o) := by
  cases o with
  | none =>
    intro u vu
    obtain ⟨b,rfl⟩ : ∃ b, u = [b] := by
      simp only [vacW] at vu
      cases vu with | cons _ t => cases t; exact ⟨_,rfl⟩
    simp only [vjoinF,vjoinG,vjoinScale,vacW,vacS,vlistS]
    rw [MagicBlocks.sumOver_delta T.alphabet.dim _ [b] (by
      simp only [vacW] at vu; exact vu)]
    simp
  | some ω₂ =>
    have h₂ := h ω₂ rfl
    obtain ⟨hC,lC⟩ := X.productMem s ω₂ h₂ ω hω
    intro u vu
    have law := T.currentSplitE_vacuum (X := X) hω h₂ u vu
    obtain ⟨b,a,rfl⟩ : ∃ b a, u = [b,a] := by
      cases vu with | cons _ t => cases t with | cons _ t2 => cases t2; exact ⟨_,_,rfl⟩
    simp only [vjoinF,vjoinG,vjoinScale,vacW,vacS,vlistS,lC]
    rw [law]
    simp

/-- The juxtaposed states of two factors, on an assignment of their words. -/
theorem vlistS_pair {a b : Option ℕ} {x : List ℕ} (vx : Valid T.alphabet.dim (X.vacW a ++ X.vacW b) x) :
    X.vlistS [a,b] x = X.vacS a (x.take (X.vacW a).length) * X.vacS b (x.drop (X.vacW a).length) := by
  have l := fuseValid_length vx.drop_append
  simp [vlistS,List.take_of_length_le (le_of_eq l),List.drop_of_length_le (le_of_eq l)]

/-- The juxtaposed states of three factors, on an assignment of their words. -/
theorem vlistS_three {a b c : Option ℕ} {x : List ℕ}
    (vx : Valid T.alphabet.dim (X.vacW a ++ (X.vacW b ++ X.vacW c)) x) :
    X.vlistS [a,b,c] x = X.vacS a (x.take (X.vacW a).length) *
      (X.vacS b ((x.drop (X.vacW a).length).take (X.vacW b).length) *
        X.vacS c ((x.drop (X.vacW a).length).drop (X.vacW b).length)) := by
  have l := fuseValid_length vx.drop_append.drop_append
  simp only [vlistS]
  rw [List.take_of_length_le (le_of_eq l),List.drop_of_length_le (le_of_eq l)]
  simp

variable (F ws) in
/-- **Prepending a factor** of the shore `s` to the two factors `fb`, `fa` of the normal form: the identity for an
empty factor; a factor of the shore of `fb` is joined to `fb`; a factor of the other shore crosses `fb` by the inverse
transport through the one-letter word of its current and is joined to `fa`. -/
def vprependE (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) : Expr :=
  match o with
  | none => .tensor (X.idOpt F fb) (X.idOpt F fa)
  | some ω => if s then .tensor (X.vjoinE F ω fb) (X.idOpt F fa)
      else .comp (.tensor (X.idOpt F (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb)) (X.vjoinE F ω fa))
        (.tensor (X.tauOpt F ws (F.letter (X.vacLetter ω) true) fb) (X.idOpt F fa))

variable (F ws) in
/-- The two factors after prepending. -/
def vprependF (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) : Option ℕ × Option ℕ :=
  match o with
  | none => (fb,fa)
  | some ω => if s then (X.vjoinF ω fb,fa)
      else (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb,X.vjoinF ω fa)

variable (F ws) in
/-- The scale of prepending. -/
def vprependScale (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) : K :=
  match o with
  | none => 1
  | some ω => if s then X.vjoinScale ω fb
      else X.tauScale (ws.word (F.letter (X.vacLetter ω) true)) fb * X.vjoinScale ω fa

/-- **The identity of a factor feeds its vacuum to itself.** -/
theorem nfeeds_idOpt (fits : T.FuseFits X F ws cross) {s : Bool} {o : Option ℕ} (h : T.FactorOK s o) :
    (X.idOpt F o).NFeeds T.alphabet ws T.strandPasses (X.vacW o) (X.vacW o) (X.vacS o) (X.vacS o) 1 :=
  ⟨_,X.ndn_idOpt fits h,feedsVacua_identity _ _⟩

/-- **The splitting of the joined factor**, as a natural map feeding vacua. -/
theorem nfeeds_vjoinE (fits : T.FuseFits X F ws cross) {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) {o : Option ℕ}
    (h : T.FactorOK s o) :
    (X.vjoinE F ω o).NFeeds T.alphabet ws T.strandPasses (X.vacW (X.vjoinF ω o)) (X.vacW (some ω) ++ X.vacW o)
      (X.vacS (X.vjoinF ω o)) (X.vlistS [some ω,o]) (X.vjoinScale ω o) :=
  ⟨_,X.ndn_vjoinE fits hω h,X.feeds_vjoinE hω h⟩

/-- **A factor crossing the one-letter word of a vacuum**, fed by that vacuum, as a natural map feeding vacua. -/
theorem nfeeds_cross (fits : T.FuseFits X F ws cross) {s s' : Bool} {ω : ℕ}
    (hω : ω ∈ T.vacua s) {o : Option ℕ} (h : T.FactorOK s' o) :
    (X.tauOpt F ws (F.letter (X.vacLetter ω) true) o).NFeeds T.alphabet ws T.strandPasses
      (X.vacW (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) o) ++ ws.word (F.letter (X.vacLetter ω) true))
      (ws.word (F.letter (X.vacLetter ω) true) ++ X.vacW o)
      (fun y => X.vacS (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) o)
          (y.take (X.vacW (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) o)).length) *
        X.vacS (some ω) (y.drop (X.vacW (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) o)).length))
      (fun y => X.vacS (some ω) (y.take (ws.word (F.letter (X.vacLetter ω) true)).length) *
        X.vacS o (y.drop (ws.word (F.letter (X.vacLetter ω) true)).length))
      (X.tauScale (ws.word (F.letter (X.vacLetter ω) true)) o) :=
  ⟨_,X.ndn_tauOpt fits (fits.crossLetter s ω hω) h,
    (X.carries_tauOpt fits (fits.crossLetter s ω hω) h).feeds⟩

/-- **Prepending a factor feeds the two new factors** to a multiple of the prepended factor beside the two old ones
(Section 14). -/
theorem nfeeds_vprependE (fits : T.FuseFits X F ws cross) {o : Option ℕ} {s : Bool}
    (ho : T.FactorOK s o) {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    (X.vprependE F ws o s fb fa).NFeeds T.alphabet ws T.strandPasses
      (X.vacW (X.vprependF F ws o s fb fa).1 ++ X.vacW (X.vprependF F ws o s fb fa).2)
      (X.vacW o ++ (X.vacW fb ++ X.vacW fa))
      (X.vlistS [(X.vprependF F ws o s fb fa).1,(X.vprependF F ws o s fb fa).2]) (X.vlistS [o,fb,fa])
      (X.vprependScale F ws o s fb fa) := by
  cases o with
  | none =>
    refine ((Expr.NFeeds.tensor (X.nfeeds_idOpt fits hb) (X.nfeeds_idOpt fits ha)).cast rfl
      (by simp [vacW])).congr (fun i vi => (X.vlistS_pair vi).symm) (fun y vy => ?_) (by simp [vprependScale])
    rw [show X.vlistS [none,fb,fa] y = X.vlistS [fb,fa] y by simp [vlistS,vacW,vacS]]
    exact (X.vlistS_pair (by simpa [vacW] using vy)).symm
  | some ω =>
    cases s with
    | true =>
      have hω := ho ω rfl
      refine ((Expr.NFeeds.tensor (X.nfeeds_vjoinE fits hω hb) (X.nfeeds_idOpt fits ha)).cast rfl
        (List.append_assoc _ _ _)).congr (fun i vi => (X.vlistS_pair vi).symm) (fun y vy => ?_)
        (by simp [vprependScale])
      have vy' : Valid T.alphabet.dim ((X.vacW (some ω) ++ X.vacW fb) ++ X.vacW fa) y := by
        rw [List.append_assoc]; exact vy
      rw [X.vlistS_pair vy'.take_append,X.vlistS_three vy]
      exact tensorState_assoc _ _ _ y vy'
    | false =>
      have hω := ho ω rfl
      have hx := fits.letter false ω hω true
      have oldX := (fits.crossOld _ (fits.crossLetter false ω hω)).1
      have basedX := (fits.crossOld _ (fits.crossLetter false ω hω)).2
      have hb' := X.factorOK_crossF hb oldX basedX
      have hlen : (ws.word (F.letter (X.vacLetter ω) true)).length = (X.vacW (some ω)).length := by rw [hx]; rfl
      have first := Expr.NFeeds.tensor (X.nfeeds_idOpt fits hb') (X.nfeeds_vjoinE fits hω ha)
      have second := Expr.NFeeds.tensor (X.nfeeds_cross fits hω hb) (X.nfeeds_idOpt fits ha)
      have second' := (second.cast (W₁' := X.vacW (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb) ++
          (X.vacW (some ω) ++ X.vacW fa)) (by
            rw [List.append_assoc,show ws.word (F.letter (X.vacLetter ω) true) ++ X.vacW fa =
              X.vacW (some ω) ++ X.vacW fa by rw [hx]; rfl]) rfl).congr (w' :=
          fun x => X.vacS (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb)
            (x.take (X.vacW (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb)).length) *
          X.vlistS [some ω,fa] (x.drop (X.vacW (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb)).length))
        (fun i vi => ?_) (fun _ _ => rfl) rfl
      · have total := (first.comp second').cast rfl (W₁ := X.vacW (some ω) ++ (X.vacW fb ++ X.vacW fa)) (by
          rw [hx,List.append_assoc]; rfl)
        refine total.congr (fun i vi => (X.vlistS_pair vi).symm) (fun y vy => ?_) (by simp [vprependScale]; ring)
        have vy' : Valid T.alphabet.dim ((ws.word (F.letter (X.vacLetter ω) true) ++ X.vacW fb) ++ X.vacW fa) y := by
          rw [hx,List.append_assoc]; exact vy
        rw [tensorState_assoc _ _ _ y vy',X.vlistS_three vy,hlen]
      · have e : (X.vacW (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb) ++
            ws.word (F.letter (X.vacLetter ω) true)) ++ X.vacW fa =
            X.vacW (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb) ++ (X.vacW (some ω) ++ X.vacW fa) := by
          rw [List.append_assoc,show ws.word (F.letter (X.vacLetter ω) true) ++ X.vacW fa =
            X.vacW (some ω) ++ X.vacW fa by rw [hx]; rfl]
        have vi' : Valid T.alphabet.dim ((X.vacW (X.crossF (ws.word (F.letter (X.vacLetter ω) true)) fb) ++
            ws.word (F.letter (X.vacLetter ω) true)) ++ X.vacW fa) i := by
          rw [e]; exact vi
        rw [tensorState_assoc _ _ _ i vi',X.vlistS_pair vi.drop_append,hlen]

/-- Prepending keeps the two factors correct. -/
theorem factorOK_vprependF (fits : T.FuseFits X F ws cross) {o : Option ℕ} {s : Bool} (ho : T.FactorOK s o)
    {fb fa : Option ℕ} (hb : T.FactorOK true fb) (ha : T.FactorOK false fa) :
    T.FactorOK true (X.vprependF F ws o s fb fa).1 ∧ T.FactorOK false (X.vprependF F ws o s fb fa).2 := by
  cases o with
  | none => exact ⟨hb,ha⟩
  | some ω =>
    cases s with
    | true => exact ⟨X.factorOK_vjoinF (ho ω rfl) hb,ha⟩
    | false =>
      have hω := ho ω rfl
      exact ⟨X.factorOK_crossF hb (fits.crossOld _ (fits.crossLetter false ω hω)).1
        (fits.crossOld _ (fits.crossLetter false ω hω)).2,X.factorOK_vjoinF hω ha⟩

variable (F ws) in
/-- The two factors of the normal form of a list of factors, each with its shore. -/
def vnormF : List (Option ℕ × Bool) → Option ℕ × Option ℕ
  | [] => (none,none)
  | (o,s) :: fs => X.vprependF F ws o s (vnormF fs).1 (vnormF fs).2

variable (F ws) in
/-- **The normalization of a list of factors** (Section 14): a map from the two factors of the normal form to the words
of the list, prepending the factors one at a time. -/
def vnormE : List (Option ℕ × Bool) → Expr
  | [] => .identity F.e₀
  | (o,s) :: fs => .comp (X.vprependE F ws o s (X.vnormF F ws fs).1 (X.vnormF F ws fs).2)
      (.tensor (X.idOpt F o) (vnormE fs))

variable (F ws) in
/-- The scale of the normalization. -/
def vnormScale : List (Option ℕ × Bool) → K
  | [] => 1
  | (o,s) :: fs => X.vprependScale F ws o s (X.vnormF F ws fs).1 (X.vnormF F ws fs).2 * vnormScale fs

variable (T) in
/-- Every listed factor is a factor of its shore. -/
def FactorsOK (fs : List (Option ℕ × Bool)) : Prop := ∀ p ∈ fs, T.FactorOK p.2 p.1

/-- Normalizing a list of correct factors gives correct factors. -/
theorem factorOK_vnormF (fits : T.FuseFits X F ws cross) :
    ∀ fs : List (Option ℕ × Bool), FactorsOK T fs →
      T.FactorOK true (X.vnormF F ws fs).1 ∧ T.FactorOK false (X.vnormF F ws fs).2
  | [], _ => ⟨T.factorOK_none true,T.factorOK_none false⟩
  | (o,s) :: fs, h => by
    have ih := factorOK_vnormF fits fs fun p hp => h p (List.mem_cons_of_mem _ hp)
    exact X.factorOK_vprependF fits (h (o,s) List.mem_cons_self) ih.1 ih.2

/-- **The normalization feeds the two factors** to a multiple of the juxtaposed vacua of the list (Section 14). -/
theorem nfeeds_vnormE (fits : T.FuseFits X F ws cross) :
    ∀ fs : List (Option ℕ × Bool), FactorsOK T fs →
      (X.vnormE F ws fs).NFeeds T.alphabet ws T.strandPasses
        (X.vacW (X.vnormF F ws fs).1 ++ X.vacW (X.vnormF F ws fs).2) (X.vlistW (fs.map Prod.fst))
        (X.vlistS [(X.vnormF F ws fs).1,(X.vnormF F ws fs).2]) (X.vlistS (fs.map Prod.fst)) (X.vnormScale F ws fs)
  | [], _ => by
    refine ⟨_,(Expr.ndn_identity (A := T.alphabet) (ws := ws) (ps := T.strandPasses) F.e₀).cast
      (by simp [fits.empty,vnormF,vacW]) (by simp [fits.empty,vlistW]),?_⟩
    intro u vu
    simp only [vlistW,List.map_nil,List.flatMap_nil] at vu
    cases vu
    simp [vnormF,vacW,vlistS,vacS,sumOver,vnormScale]
  | (o,s) :: fs, h => by
    have ih := nfeeds_vnormE fits fs fun p hp => h p (List.mem_cons_of_mem _ hp)
    have hfs := X.factorOK_vnormF fits fs fun p hp => h p (List.mem_cons_of_mem _ hp)
    have ho := h (o,s) List.mem_cons_self
    have P := X.nfeeds_vprependE fits ho hfs.1 hfs.2
    have Q := Expr.NFeeds.tensor (X.nfeeds_idOpt fits ho) ih
    have total := P.comp Q
    refine (total.cast rfl (by simp [vlistW])).congr (fun _ _ => rfl) (fun _ _ => rfl) ?_
    simp [vnormScale]

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
