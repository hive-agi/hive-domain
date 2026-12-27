"""Prints, as JSON, the names the module read from stdin takes from elsewhere:
the builtins it reads and the names it imports."""

import ast
import builtins
import json
import sys

nodes = list(ast.walk(ast.parse(sys.stdin.read())))
bound = {node.arg for node in nodes if isinstance(node, ast.arg)}
bound |= {node.id for node in nodes if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store)}
bound |= {node.name for node in nodes if isinstance(node, (ast.FunctionDef, ast.ClassDef))}
read = {node.id for node in nodes if isinstance(node, ast.Name)} - bound
imported = {
    alias.name
    for node in nodes
    if isinstance(node, ast.ImportFrom) and node.module != "__future__"
    for alias in node.names
}
print(json.dumps({"builtins": sorted(read & set(dir(builtins))), "imported": sorted(imported)}))
