module

public import SymPlGH.Even.Direct.White.WhitePetalFuseInit

/-!
# The recipes of the fusion read addresses of the program

Lemma 14.23 (recipes lie inside the word program). When the addresses of the
fusion and the addresses of the ports lie below `n` (`FuseAddrs.Below`), every recipe the fusion builds reads addresses
below `n`: the factors, the transports and the normalization (`ReplayTable.FoldedExtraction.within_vnormE`), the
rotation, juxtaposition and cap of a node, the steps and the whole elimination
(`ReplayTable.FoldedExtraction.within_eliminateNF`), the juxtaposition of the remaining nodes and the owner of the fused
node (`ReplayTable.FoldedExtraction.within_ownerRecipe`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The addresses of a fusion lie below `n`.** -/
structure FuseAddrs.Below (F : FuseAddrs) (n : ℕ) : Prop where
  e₀ : F.e₀ < n
  letter : ∀ M b, F.letter M b < n
  transCut : ∀ x M, F.transCut x M < n
  transWord : ∀ x M, F.transWord x M < n
  prodWord : ∀ L R, F.prodWord L R < n

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs} {n : ℕ}

/-- The optional identity reads addresses below `n`. -/
theorem within_idOpt (hF : F.Below n) (o : Option ℕ) : (X.idOpt F o).Within n := by
  cases o with
  | none => exact hF.e₀
  | some ω => exact hF.letter _ _

/-- The vacuum expression reads addresses below `n`. -/
theorem within_vexprE (hF : F.Below n) (o : Option ℕ) : (X.vexprE F o).Within n := by
  cases o with
  | none => exact hF.e₀
  | some ω => exact ⟨hF.e₀,hF.letter _ _⟩

/-- The optional crossing reads addresses below `n`. -/
theorem within_tauOpt (hF : F.Below n) {ws : WordProgram} {x : ℕ} (hx : x < n) (o : Option ℕ) :
    (X.tauOpt F ws x o).Within n := by
  cases o with
  | none => exact hx
  | some ω =>
    by_cases hX : ws.word x = []
    · rw [X.tauOpt_nil hX]
      exact hF.letter _ _
    rw [X.tauOpt_of_ne hX]
    refine bendOutE_within hF.e₀ (hF.letter _ _) (hF.letter _ _) ?_
      (bendInE_within hF.e₀ (hF.letter _ _) (hF.letter _ _) ?_ ⟨hF.transCut _ _,hF.transWord _ _⟩)
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl
      · exact hx
      · exact hF.letter _ _
    · intro y hy
      rw [List.mem_singleton.mp hy]
      exact hx

/-- The pair crossing reads addresses below `n`. -/
theorem within_pairTransE (hF : F.Below n) {ws : WordProgram} {x : ℕ} (hx : x < n) (fb fa : Option ℕ) :
    (X.pairTransE F ws x fb fa).Within n :=
  ⟨⟨X.within_idOpt hF _,X.within_tauOpt hF hx _⟩,⟨X.within_tauOpt hF hx _,X.within_idOpt hF _⟩⟩

/-- Joining a vacuum reads addresses below `n`. -/
theorem within_vjoinE (hF : F.Below n) (ω : ℕ) (o : Option ℕ) : (X.vjoinE F ω o).Within n := by
  cases o with
  | none =>
    show (X.idOpt F (some ω)).Within n
    exact X.within_idOpt hF _
  | some ω₂ =>
    refine bendE_within hF.e₀ (hF.letter _ _) ?_ ?_ ⟨hF.e₀,hF.prodWord _ _⟩
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rw [hy]; exact hF.letter _ _
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl
      · exact hF.letter _ _
      · exact hF.letter _ _

/-- Prepending reads addresses below `n`. -/
theorem within_vprependE (hF : F.Below n) (ws : WordProgram) (o : Option ℕ) (s : Bool) (fb fa : Option ℕ) :
    (X.vprependE F ws o s fb fa).Within n := by
  cases o with
  | none => exact ⟨X.within_idOpt hF _,X.within_idOpt hF _⟩
  | some ω =>
    cases s with
    | true => exact ⟨X.within_vjoinE hF _ _,X.within_idOpt hF _⟩
    | false =>
      exact ⟨⟨X.within_idOpt hF _,X.within_vjoinE hF _ _⟩,⟨X.within_tauOpt hF (hF.letter _ _) _,X.within_idOpt hF _⟩⟩

/-- Normalizing reads addresses below `n`. -/
theorem within_vnormE (hF : F.Below n) (ws : WordProgram) :
    ∀ fs : List (Option ℕ × Bool), (X.vnormE F ws fs).Within n
  | [] => hF.e₀
  | (o,s) :: fs => ⟨X.within_vprependE hF ws o s _ _,⟨X.within_idOpt hF o,within_vnormE hF ws fs⟩⟩

variable {ws : WordProgram} {pa : ℕ × Bool → ℕ}

/-- The vacuum addresses are below `n`. -/
theorem within_vacAddrs (hF : F.Below n) (o : Option ℕ) : ∀ a ∈ X.vacAddrs F o, a < n := by
  intro a ha
  cases o with
  | none => simp [vacAddrs] at ha
  | some ω =>
    simp only [vacAddrs,List.mem_singleton] at ha
    rw [ha]; exact hF.letter _ _

/-- Rotating a payload keeps its map within `n`. -/
theorem within_rotPay (hF : F.Below n) (hpa : ∀ q, pa q < n) (p : ℕ × Bool) (rest : List (ℕ × Bool))
    {pay : NFPay K} (h : pay.map.Within n) : (X.rotPay F ws pa p rest pay).map.Within n := by
  refine rotPastE_within hF.e₀ (hpa _) (hpa _) (fun a ha => ?_) (fun a ha => ?_)
    (X.within_pairTransE hF (hpa _) _ _) h
  · rcases List.mem_append.mp ha with h1 | h1
    · exact X.within_vacAddrs hF _ a h1
    · exact X.within_vacAddrs hF _ a h1
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
    exact hpa q

omit [Field K] [StarRing K] in
/-- Capping a payload keeps its map within `n`. -/
theorem within_capNFPay (hF : F.Below n) (hpa : ∀ q, pa q < n) (q' : ℕ × Bool) (L R : List (ℕ × Bool))
    {pay : NFPay K} (h : pay.map.Within n) : (capNFPay F pa q' L R pay).map.Within n := by
  refine capAtE_within hF.e₀ (hpa _) (fun a ha => ?_) (fun a ha => ?_) h
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
    exact hpa q
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
    exact hpa q

/-- The tensor of payloads keeps the map within `n`. -/
theorem within_tensorPay (hF : F.Below n) {pay₁ pay₂ : NFPay K} (h₁ : pay₁.map.Within n) (h₂ : pay₂.map.Within n) :
    (X.tensorPay F ws pay₁ pay₂).map.Within n :=
  ⟨X.within_vnormE hF ws _,⟨h₁,h₂⟩⟩

/-- Iterated rotation keeps the map within `n`. -/
theorem within_rotKNF (hF : F.Below n) (hpa : ∀ q, pa q < n) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), x.2.map.Within n → (X.rotKNF F ws pa k x).2.map.Within n
  | 0, _, h => h
  | _ + 1, ([],_), h => h
  | k + 1, (p :: row,pay), h => by
    rw [rotKNF]
    exact within_rotKNF hF hpa k _ (X.within_rotPay hF hpa p row h)

/-- Fusion keeps the map within `n`. -/
theorem within_fuseNF (hF : F.Below n) (hpa : ∀ q, pa q < n) (p : ℕ × Bool) {x y : List (ℕ × Bool) × NFPay K}
    (hx : x.2.map.Within n) (hy : y.2.map.Within n) : (X.fuseNF F ws pa p x y).2.map.Within n :=
  within_capNFPay hF hpa _ _ _
    (X.within_tensorPay hF (X.within_rotKNF hF hpa _ _ hy) (X.within_rotKNF hF hpa _ _ hx))

/-- Capping a loop keeps the map within `n`. -/
theorem within_capLoopNF (hF : F.Below n) (hpa : ∀ q, pa q < n) (p : ℕ × Bool) {x : List (ℕ × Bool) × NFPay K}
    (hx : x.2.map.Within n) : (X.capLoopNF F ws pa p x).2.map.Within n :=
  within_capNFPay hF hpa _ _ _ (X.within_rotKNF hF hpa _ _ hx)

/-- An elimination step keeps the maps within `n`. -/
theorem within_elimStepNF (hF : F.Below n) (hpa : ∀ q, pa q < n) {nodes : List (List (ℕ × Bool) × NFPay K)}
    (h : ∀ x ∈ nodes, x.2.map.Within n) : ∀ x ∈ X.elimStepNF F ws pa nodes, x.2.map.Within n := by
  unfold elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p,x,y,rest⟩ := q
    obtain ⟨perm,_,_⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact X.within_fuseNF hF hpa p (h x (perm.symm.subset List.mem_cons_self))
        (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p,x,rest⟩ := q
      obtain ⟨perm,_,_⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact X.within_capLoopNF hF hpa p (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

/-- **The recipes of the elimination read addresses below `n`.** -/
theorem within_eliminateNF (hF : F.Below n) (hpa : ∀ q, pa q < n) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, x.2.map.Within n) →
      ∀ x ∈ X.eliminateNF F ws pa k nodes, x.2.map.Within n
  | 0, _, h => h
  | k + 1, _, h => within_eliminateNF hF hpa k _ (X.within_elimStepNF hF hpa h)

/-- Closing keeps the map within `n`. -/
theorem within_closeNF (hF : F.Below n) :
    ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, x.2.map.Within n) →
      (X.closeNF F ws nodes).2.map.Within n
  | [], _ => hF.e₀
  | x :: xs, h => X.within_tensorPay hF (h x List.mem_cons_self)
      (within_closeNF hF xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The owner of the fused node reads addresses below `n`.** -/
theorem within_ownerRecipe (hF : F.Below n) {pay : NFPay K} (h : pay.map.Within n) :
    (X.ownerRecipe F pay).Within n :=
  ⟨⟨X.within_vexprE hF _,X.within_vexprE hF _⟩,h⟩

/-- Splitting a factor keeps its second part within `n`. -/
theorem within_factorSplit {e : Expr} (h : e.Within n) : (factorSplit e).2.Within n := by
  cases e with
  | coupon l x y => exact h.2
  | identity w => exact h
  | cup w => exact h
  | cap w => exact h
  | comp f g => exact h
  | tensor f g => exact h

variable {rowAddr : ℕ → ℕ}

/-- **The payload of a node at the start of the fusion reads addresses below `n`**, when its recipe does. -/
theorem within_initPay (hF : F.Below n) (hpa : ∀ q, pa q < n) (hrow : ∀ i, rowAddr i < n) (i : ℕ) (v : MacroVertex)
    (hv : ∀ recipe, v.1 = .inr recipe → recipe.Within n) : (initPay T F pa rowAddr i v).map.Within n := by
  obtain ⟨kind,ports⟩ := v
  cases kind with
  | inl l =>
    by_cases ht : l ∈ T.vacua true
    · simp only [initPay,ht,ite_true]
      exact hpa _
    · by_cases hf : l ∈ T.vacua false
      · simp only [initPay,ht,hf,ite_true,ite_false]
        exact hpa _
      · simp only [initPay,ht,hf,ite_false]
        exact ⟨hF.e₀,hrow i⟩
  | inr r =>
    have hr := hv r rfl
    cases r with
    | comp f J₀ =>
      cases f with
      | tensor vb va => exact ⟨⟨within_factorSplit hr.1.1,within_factorSplit hr.1.2⟩,hr.2⟩
      | coupon l s t => exact hr
      | identity w => exact hr
      | cup w => exact hr
      | cap w => exact hr
      | comp f g => exact hr
    | coupon l s t => exact hr
    | identity w => exact hr
    | cup w => exact hr
    | cap w => exact hr
    | tensor f g => exact hr

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
