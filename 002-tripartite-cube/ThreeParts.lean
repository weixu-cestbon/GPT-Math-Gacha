import Mathlib
namespace ThreeParts
open Finset
abbrev K := ZMod 2
abbrev Label := K × K
def wt (a : K) : ℤ := if a = 0 then 0 else 1
def ind {α : Type} [DecidableEq α] (x y : α) : ℤ := if x=y then 1 else 0

variable {T : Type} [Fintype T]
abbrev Mat (X : Type) := X → X → K
def Capacity (h : ℤ) (A B C : Mat T) : Prop :=
  (∀ j z, ∑ i, wt (A i j+B j z+C z i) ≤ h) ∧
  (∀ i z, ∑ j, wt (A i j+B j z+C z i) ≤ h) ∧
  (∀ i j, ∑ z, wt (A i j+B j z+C z i) ≤ h)
def Realizes (T : Type) [Fintype T] (h N : ℤ) : Prop :=
  ∃ A B C : Mat T, Capacity h A B C ∧ (∃ i j z, A i j+B j z+C z i≠0) ∧
    (∑ z, ∑ i, ∑ j, wt (A i j+B j z+C z i))=N


abbrev Vec (m : ℕ) := Fin m → K
variable {m : ℕ}
def pairing (x y : Vec m) := ∑ i, x i * y i
def entry (x y z : Vec m) : K :=
  (if x=y then 1 else 0) + ((if z=0 then 0 else 1) + pairing y z) + pairing x z

lemma leftPlus (x y z : Vec m) : pairing (x+y) z = pairing x z + pairing y z := by
  simp [pairing,add_mul,Finset.sum_add_distrib]
lemma commuteDot (x y : Vec m) : pairing x y = pairing y x :=
  sum_congr rfl fun _ _ => mul_comm _ _
lemma rightZero (x : Vec m) : pairing x 0=0 := by simp [pairing]
lemma oneOrZero : ∀ u : K, u=0 ∨ u=1 := by decide
lemma doubleZero : ∀ u : K, u+u=0 := by decide
lemma scalarTwist : ∀ u a : K, ind u a + ind (u+1) a = 1 := by decide
lemma scalarVal : ∀ u a : K, wt (0 + (1+a) + u)=ind u a := by decide
lemma scalarZero : ∀ u a : K, ind (u+a) (0:K)=ind u a := by decide
lemma cancel : ∀ u a : K, u+a=0 → u=a := by decide

theorem twice {z : Vec m} (hz : z≠0) (a : K) :
    2 * (∑ x : Vec m, ind (pairing x z) a) = (Fintype.card (Vec m):ℤ) := by
  have iz : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i,hi⟩ := iz
  have ei : z i=1 := (oneOrZero _).resolve_left hi
  let v : Vec m := fun j => if i=j then 1 else 0
  have ep : pairing v z = 1 := by simp [v,pairing,ite_mul,ei]
  let f := fun x => ind (pairing x z) a
  have add : (∑ x, f (x+v)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight v) f
  change 2 * (∑ x, f x) = _
  rw [two_mul]
  have u : (∑ x, f x) + ∑ x, f (x+v) = (Fintype.card (Vec m):ℤ) := by
    rw [← sum_add_distrib]
    have ct : ∀ x, f x+f (x+v) = 1 := fun x => by
      simp only [f,leftPlus,ep,scalarTwist]
    simp [ct]
  linarith

theorem xline (y z : Vec m) (h : ℤ) (hc : (Fintype.card (Vec m):ℤ)=2*h+2) :
    (∑ x, wt (entry x y z)) = if z=0 then 1 else h := by
  by_cases hz : z=0
  · subst z
    have w : ∀ x, wt (entry x y 0) = ind x y := by
      intro x
      by_cases q : x=y <;> simp [entry,rightZero,wt,ind,q]
    simp [w,ind]
  · have w : ∀ x, wt (entry x y z) = ind (pairing x z) (pairing y z) - ind x y := by
      intro x
      by_cases e : x=y
      · subst x
        have idem : ∀ t : K, wt (1+(1+t)+t)=0 := by decide
        simp [entry,hz,idem,ind]
      · rw [entry,ite_eq_right e,ite_eq_right hz,scalarVal]
        simp [ind,e]
    simp_rw [w]
    rw [sum_sub_distrib,ite_eq_right hz]
    have ss : (∑ x : Vec m, ind x y)=1 := by simp [ind]
    rw [ss]
    linarith [twice hz (pairing y z)]

lemma symmetricEntry (x y z : Vec m) : entry x y z = entry y x z := by
  unfold entry
  by_cases h : x=y
  · rw [h]
  simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
  abel

theorem zline (x y : Vec m) (h : ℤ) (hc : (Fintype.card (Vec m):ℤ)=2*h+2) :
    (∑ z, wt (entry x y z)) = if x=y then 1 else h := by
  by_cases e : x=y
  · subst y
    have idem : ∀ t : K, wt (1+(1+t)+t)=0 := by decide
    have w : ∀ z, wt (entry x x z) = ind z 0 := by
      intro z
      by_cases p : z=0 <;> simp [entry,p,rightZero,ind,idem]
      decide
    simp [w,ind]
  · have hn : x+y≠0 := fun g => e (funext fun i => cancel _ _ (congrFun g i))
    have w : ∀ z, wt (entry x y z) = ind (pairing z (x+y)) (0:K) - ind z 0 := by
      intro z
      by_cases q : z=0
      · simp [q,entry,e,ind,wt,pairing]
      · rw [entry,ite_eq_right e,ite_eq_right q,scalarVal,commuteDot z (x+y),leftPlus,scalarZero]
        simp [ind,q]
    simp_rw [w]
    rw [sum_sub_distrib,ite_eq_right e]
    have ss : (∑ z : Vec m, ind z 0)=1 := by simp [ind]
    rw [ss]
    linarith [twice hn 0]

theorem highWeight (e : T ≃ Vec m) (h : ℤ) (hp : 1≤h) (hc : (Fintype.card (Vec m):ℤ)=2*h+2) :
    let q := (Fintype.card (Vec m) : ℤ)
    Realizes T h (q+(q-1)*q*h) := by
  let A : Mat T := fun i j => if e i=e j then 1 else 0
  let B : Mat T := fun j z => (if e z=0 then 0 else 1) + pairing (e j) (e z)
  let C : Mat T := fun z i => pairing (e i) (e z)
  have l : ∀ j z, (∑ i : T, wt (entry (e i) (e j) (e z))) = if e z=0 then 1 else h :=
    fun j z => (e.sum_comp (fun w => wt (entry w (e j) (e z)))).trans (xline _ _ _ hc)
  have m' : ∀ i z, (∑ j : T, wt (entry (e i) (e j) (e z))) = if e z=0 then 1 else h := by
    intro i z
    exact (sum_congr rfl fun j _ => congrArg wt (symmetricEntry (e i) (e j) (e z))).trans (l i z)
  refine ⟨A,B,C,⟨?_,?_,?_⟩,?_,?_⟩
  · intro j z
    change (∑ i, wt (entry (e i) (e j) (e z))) ≤ h
    rw [l]
    split <;> omega
  · intro i z
    change (∑ j, wt (entry (e i) (e j) (e z))) ≤ h
    rw [m']
    split <;> omega
  · intro i j
    change (∑ z, wt (entry (e i) (e j) (e z))) ≤ h
    rw [e.sum_comp (fun w => wt (entry (e i) (e j) w)),zline _ _ h hc]
    split <;> omega
  · let i := e.symm 0
    exact ⟨i,i,i,show entry (e i) (e i) (e i)≠0 by simp [i,entry,rightZero]⟩
  · change (∑ z, ∑ i, ∑ j, wt (entry (e i) (e j) (e z))) = _
    have sumz : (∑ z : T, if e z=0 then (1:ℤ) else h) =
        1+((Fintype.card (Vec m):ℤ)-1)*h := by
      rw [e.sum_comp (fun z => if z=0 then (1:ℤ) else h)]
      have eq : ∀ z : Vec m, (if z=0 then (1:ℤ) else h) = h + (1-h)*ind z 0 := by
        intro z
        by_cases b : z=0 <;> simp [b,ind]
      simp_rw [eq]
      rw [sum_add_distrib,← Finset.mul_sum]
      simp [ind]
      ring
    simp_rw [m',sum_const,card_univ,nsmul_eq_mul]
    rw [← Finset.mul_sum,sumz,Fintype.card_congr e]
    ring

theorem realizes176 : Realizes (Fin 8) 3 176 := by
  have c : Fintype.card (Vec 3) = 8 := by simp [Vec,K,ZMod.card]
  have e : Fin 8 ≃ Vec 3 := Fintype.equivOfCardEq (by simp [c])
  have p := highWeight e 3 (by decide) (by rw [c];norm_num)
  norm_num [c] at p
  exact p
#print axioms twice
#print axioms xline
#print axioms zline
#print axioms highWeight
#print axioms realizes176
end ThreeParts
