module

public import SymPlGH.Decision.Compile.Bal.OddCol.SizeMems
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeIntsComp

/-!
# The number of the listed membership maps is computable

Theorems 44.4 and 45.2 (all the bounds are effective): the bounds of `SizeMems` on the
membership maps of a graded table (`memListB`) and of the answer tests of the decoding (`decMapsB`) are primitive
recursive in the size parameters, and so is the number `oNM` of the listed membership maps at the integers of a code
(`oNM_primrec`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Bounded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut SymPlGH.Algorithm

section Prim

variable {α : Type} [Primcodable α]

/-- `flatCardB` is primitive recursive in its arguments. -/
theorem flatCardB_primrec' {fN fW fl : α → ℕ} (hN : Primrec fN) (hW : Primrec fW) (hl : Primrec fl) :
    Primrec fun a => flatCardB (fN a) (fW a) (fl a) :=
  (primrec₂_natPow.comp hN (Primrec.nat_mul.comp hl (primrec₂_natPow.comp hW hl))).of_eq fun _ => rfl

/-- `pathCardB` is primitive recursive in its arguments. -/
theorem pathCardB_primrec' {fN fW fl : α → ℕ} (hN : Primrec fN) (hW : Primrec fW) (hl : Primrec fl) :
    Primrec fun a => pathCardB (fN a) (fW a) (fl a) :=
  (primrec₂_natPow.comp (Primrec.nat_mul.comp hN (primrec₂_natPow.comp hN (Primrec.nat_mul.comp hW
    (Primrec.nat_mul.comp hl (primrec₂_natPow.comp hW hl))))) (redB_primrec' hl)).of_eq fun _ => rfl

/-- `memListB` is primitive recursive in its arguments. -/
theorem memListB_primrec' {fT fO fD fF fB fN fW fS fG fd : α → ℕ} (hT : Primrec fT) (hF : Primrec fF)
    (hB : Primrec fB) (hN : Primrec fN) (hW : Primrec fW) (hS : Primrec fS) (hG : Primrec fG) (hd : Primrec fd) :
    Primrec fun a => memListB ⟨fT a, fO a, fD a, fF a, fB a, fN a, fW a, fS a⟩ (fG a) (fd a) := by
  have add := Primrec.nat_add
  have mul := Primrec.nat_mul
  have hR := add.comp (mul.comp (mul.comp (Primrec.const 4) hF) hF) (mul.comp (Primrec.const 3) hF)
  have hNN := mul.comp hN hN
  have hB2 := add.comp hB (Primrec.const 2)
  have hfl1 := flatCardB_primrec' hN hW hB2
  have hpc := pathCardB_primrec' hN hW (mul.comp (Primrec.const 2) hB2)
  have hfl2 := flatCardB_primrec' hN hW (mul.comp (Primrec.const 2) hB2)
  have hfl3 := flatCardB_primrec' hN hW hS
  have t1 := mul.comp (mul.comp (Primrec.const 2) hF) (mul.comp (add.comp hT (Primrec.const 1)) hNN)
  have t2 := mul.comp hR hNN
  have t3 := mul.comp hN hNN
  have t4 := mul.comp (mul.comp (Primrec.const 2) hF) (add.comp (add.comp (mul.comp (mul.comp hNN hN)
    (add.comp (Primrec.const 2) (mul.comp (Primrec.const 2) hT))) (mul.comp hG (primrec₂_natPow.comp hN hd))) hN)
  have t5 := mul.comp hR (mul.comp (add.comp hT (Primrec.const 1)) (mul.comp (mul.comp hfl1 hN)
    (mul.comp hN hfl1)))
  have t6 := mul.comp (mul.comp hR (mul.comp hR hB2)) (mul.comp hpc (mul.comp hpc hfl2))
  have t7 := mul.comp hN (mul.comp hN (mul.comp hN hfl3))
  exact (add.comp (add.comp (add.comp (add.comp (add.comp (add.comp t1 t2) t3) t4) t5) t6) t7).of_eq fun _ => rfl

/-- `memTildeB` is primitive recursive in its arguments. -/
theorem memTildeB_primrec' {fT fO fD fF fB fN fW fS fn : α → ℕ} (hN : Primrec fN) (hW : Primrec fW)
    (hS : Primrec fS) (hn : Primrec fn) :
    Primrec fun a => memTildeB ⟨fT a, fO a, fD a, fF a, fB a, fN a, fW a, fS a⟩ (fn a) := by
  have hA := ansCardB_primrec' hN hW hS hn
  have hP := primrec₂_natPow.comp (Primrec.succ.comp hN) (Primrec.nat_add.comp hn (Primrec.const 4))
  exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp hN hN) (Primrec.nat_mul.comp hP (Primrec.nat_mul.comp hP
    (Primrec.nat_mul.comp hA hA)))).of_eq fun _ => rfl

/-- `memCmpB` is primitive recursive in its arguments. -/
theorem memCmpB_primrec' {fT fO fD fF fB fN fW fS fn : α → ℕ} (hN : Primrec fN) (hW : Primrec fW)
    (hS : Primrec fS) (hn : Primrec fn) :
    Primrec fun a => memCmpB ⟨fT a, fO a, fD a, fF a, fB a, fN a, fW a, fS a⟩ (fn a) := by
  have hA := ansCardB_primrec' hN hW hS hn
  exact (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
    (Primrec.nat_mul.comp hN (Primrec.nat_mul.comp hN hN))) (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec.nat_mul.comp hN hN))) hN) (Primrec.nat_mul.comp hA hA)).of_eq fun _ => rfl

/-- `decMapsB` is primitive recursive in its arguments. -/
theorem decMapsB_primrec' {fT fO fD fF fB fN fW fS fg fn : α → ℕ} (hN : Primrec fN) (hW : Primrec fW)
    (hS : Primrec fS) (hg : Primrec fg) (hn : Primrec fn) :
    Primrec fun a => decMapsB ⟨fT a, fO a, fD a, fF a, fB a, fN a, fW a, fS a⟩ (fg a) (fn a) :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp hg (memTildeB_primrec' (fT := fT) (fO := fO) (fD := fD) (fF := fF)
    (fB := fB) hN hW hS hn)) (memCmpB_primrec' (fT := fT) (fO := fO) (fD := fD) (fF := fF) (fB := fB) hN hW hS
      hn)).of_eq fun _ => rfl

variable {f : α → OddInts} (hf : Primrec f)
include hf

/-- `oNG` is primitive recursive as a function of the tuple of its arguments. -/
theorem oNG_primrec' : Primrec fun a => oNG (f a) := by
  have hT1 := Primrec.succ.comp (oTabN_primrec' hf)
  have hG := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (oddGensN_primrec' (Primrec.fst.comp hf)
    (Primrec.fst.comp (Primrec.snd.comp hf)))) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fst.comp (Primrec.snd.comp hf)))
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hT1 hT1))
      (Primrec.nat_mul.comp (Primrec.const 2) hT1)) hG) (Primrec.succ.comp (oddLeafN_primrec' hf))) (Primrec.const 2)).of_eq fun _ => rfl

/-- `oNM` is primitive recursive in its arguments. -/
theorem oNM_primrec' {gN gG gd : α → ℕ} (hN : Primrec gN) (hG : Primrec gG) (hd : Primrec gd) :
    Primrec fun a => oNM (f a) (gN a) (gG a) (gd a) := by
  have hT := Primrec.nat_add.comp (Primrec.const 2) (primrec₂_natPow.comp (Primrec.const 2)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (oQ_primrec' hf))))
  have hNN := oTabNN_primrec' hf hN
  exact (Primrec.nat_add.comp (memListB_primrec' (fO := fun a => 2 + (4 * oNF (f a) + rulesB (oNF (f a)) +
      2 * (gN a + 3 * oK (f a) ^ 2 + oK (f a))) + 2 * oK (f a)) (fD := fun a => oDm (f a)) hT (oNF_primrec' hf)
      (oFB_primrec' hf) hNN (oW_primrec' hf) (oS_primrec' hf) hG hd)
    (decMapsB_primrec' (fT := fun a => 2 + 2 ^ (2 * oQ (f a) + 1)) (fO := fun a => 2 + (4 * oNF (f a) +
      rulesB (oNF (f a)) + 2 * (gN a + 3 * oK (f a) ^ 2 + oK (f a))) + 2 * oK (f a)) (fD := fun a => oDm (f a))
      (fF := fun a => oNF (f a)) (fB := fun a => oFB (f a)) hNN (oW_primrec' hf) (oS_primrec' hf)
      (oNG_primrec' hf) (oDA_primrec' hf))).of_eq fun _ => rfl

end Prim

/-- **The number of the listed membership maps is primitive recursive** in `(x, N, nG, dG)`. -/
theorem oNM_primrec : Primrec fun p : OddInts × ℕ × ℕ × ℕ => oNM p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  oNM_primrec' Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

end SymPlGH.Decision.Compile.Bal.OddCol
