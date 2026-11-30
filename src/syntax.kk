module syntax

import universe
import std/num/int64
import table

pub type expr
  NatLit(number : int, zero : int, successor : int)
  Proj(owner : int, field : int, record : expr)
  Bound(index : int)
  Sort(u : level)
  Const(name : int, us : list<level>)
  App(f : expr, x : expr, export-id : int = -1, support : int64 = (-1).int64)
  Lam(domain : expr, body : expr, binder-id : int = -1)
  Pi(domain : expr, body : expr, binder-id : int = -1)
  Let(annotation : expr, rhs : expr, body : expr)

pub struct rule
  constructor : int
  fields : int
  rhs : expr

pub struct list-constructors
  nil : int
  cons : int
  element : int
  integer : int
  zero : int
  successor : int

pub type integer-list-query
  Leading
  Gcd

pub struct interval-layout
  pair : int
  none : int
  some-ctor : int
  integer : int
  positive : int
  negative : int
  zero : int
  successor : int

pub struct constraint-normalization
  integers : list-constructors
  negative : int
  product : int
  pair : int
  none : int
  some-ctor : int
  negate : int
  divide : int
  scale-coefficients : int
  divide-coefficients : int

pub type role
  Ordinary
  Definition(height : int)
  Forward(height : int, target : int)
  Arithmetic(op : string, zero : int, successor : int, yes : int, no : int)
  Signed-arithmetic(op : string, zero : int, successor : int, positive : int, negative : int, yes : int, no : int)
  Option-default(height : int, none : int, some-ctor : int)
  Integer-list-set(height : int, constructors : list-constructors)
  Integer-list-query(height : int, query : integer-list-query, constructors : list-constructors, negative : int)
  List-recursion(height : int, maps : bool, nil : int, cons : int)
  List-zip-all(height : int, nil : int, cons : int, none : int, some-ctor : int)
  Constraint-combination(height : int, layout : interval-layout)
  Tidy-constraint(height : int, normalization : constraint-normalization)
  Quotient
  Quotient-mk
  Quotient-elim(ctor : int, major-index : int)
  Family(parameters : int, constructors : list<int>, indices : int)
  Constructor(owner : int)
  Structure-ctor(owner : int, field-count : int)
  Eliminator(preamble : int, indices : int, rules : list<rule>, k-like : bool, structure : bool)

pub struct decl
  params : list<int>
  signature : expr
  definition : maybe<expr>
  role : role
  projection-arity : int = 0

pub alias globals = table<decl>
